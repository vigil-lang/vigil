" Vigil syntax highlighting. The language server adds semantic tokens on
" top (functions, types, maps, parameters...).
if exists("b:current_syntax")
  finish
endif

syn keyword vigilConditional if elif else match case
syn keyword vigilRepeat for while
syn keyword vigilStatement return break continue pass
syn keyword vigilInclude from import as
syn keyword vigilOperator and or not in
syn keyword vigilStorage def struct enum const comptime nextgroup=vigilName skipwhite
syn keyword vigilBoolean True False
syn keyword vigilConstant None
syn keyword vigilType u8 u16 u32 u64 usize i8 i16 i32 i64 bool f64 bytes Option
syn keyword vigilBuiltin Some range print min max len stage
" contextual keywords: only at the start of a declaration
syn match vigilStorage "^\s*\zs\(protocol\|map\|event\|type\)\ze\s\+[A-Za-z_]"
syn match vigilName "[A-Za-z_][A-Za-z0-9_]*" contained
syn match vigilDecorator "^\s*\zs@\s*[A-Za-z_][A-Za-z0-9_]*"
syn match vigilNumber "\<\(0x[0-9a-fA-F_]\+\|0b[01_]\+\|0o[0-7_]\+\|[0-9][0-9_]*\)\>"
syn match vigilFloat "\<[0-9][0-9_]*\.[0-9][0-9_]*\([eE][+-]\=[0-9]\+\)\=\>"
syn match vigilEscape "\\\(x\x\x\|.\)" contained
syn region vigilString start=+f\="+ skip=+\\.+ end=+"\|$+ contains=vigilEscape
syn region vigilString start=+f\='+ skip=+\\.+ end=+'\|$+ contains=vigilEscape
syn match vigilComment "#.*$" contains=vigilTodo
syn keyword vigilTodo TODO FIXME XXX NOTE contained

hi def link vigilConditional Conditional
hi def link vigilRepeat Repeat
hi def link vigilStatement Statement
hi def link vigilInclude Include
hi def link vigilOperator Operator
hi def link vigilStorage StorageClass
hi def link vigilName Function
hi def link vigilBoolean Boolean
hi def link vigilConstant Constant
hi def link vigilType Type
hi def link vigilBuiltin Function
hi def link vigilDecorator PreProc
hi def link vigilNumber Number
hi def link vigilFloat Float
hi def link vigilEscape SpecialChar
hi def link vigilString String
hi def link vigilComment Comment
hi def link vigilTodo Todo

let b:current_syntax = "vigil"
