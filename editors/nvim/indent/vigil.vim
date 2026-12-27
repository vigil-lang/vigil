" Vigil: blocks open after `:`, as in Python, so Python's indentation rules
" fit; they read `shiftwidth`, set to 4 by the ftplugin.
if exists("b:did_indent")
  finish
endif
runtime! indent/python.vim
let b:did_indent = 1
