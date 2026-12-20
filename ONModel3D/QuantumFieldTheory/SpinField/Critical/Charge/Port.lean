module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.External

/-! Each labelled factor has its own external variables. The first
and second slots of a bond are independent even when its endpoints coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

inductive Term (V : Type)
  | edge (i j : V) (A B : ℝ)
  | field (i : V) (b : ℝ)
  | plus (i : V) (p : ℝ)
  | minus (i : V) (q : ℝ)

namespace Term

variable {V κ : Type}

def double : Term V → Bool
  | .edge .. => true
  | _ => false

def vertex (t : Term V) (s : Bool) : V :=
  match t with
  | .edge i j _ _ => if s then j else i
  | .field i _ | .plus i _ | .minus i _ => i

def degree : Term V → ℕ
  | .edge .. | .minus .. => 2
  | .field .. | .plus .. => 1

abbrev Port (κ : Type) := ((κ × Bool) × Bool × Bool) ⊕ κ

def pin (c : Bool) : (κ × Bool) ↪ Port κ where
  toFun i := .inl (i,c,false)
  inj' := by intro i j h; simpa using h

def flipSide : Port κ → Port κ
  | .inl (i,c,b) => .inl (i,c,!b)
  | .inr k => .inr k

def flipEmbedding : Port κ ↪ Port κ where
  toFun := flipSide
  inj' := Function.LeftInverse.injective (g := flipSide) (by
    rintro (⟨i,c,b⟩|k) <;> simp [flipSide])

def x (k : κ) : Port κ := pin false (k,false)
def y (k : κ) : Port κ := pin true (k,false)
def X (k : κ) : Port κ := pin false (k,true)
def Y (k : κ) : Port κ := pin true (k,true)
def h (k : κ) : Port κ := .inr k

theorem four (k : κ) : Four (x k) (y k) (X k) (Y k) := by
  constructor <;> simp [x,y,X,Y,pin]

def labelOf : Port κ → κ
  | .inl ((k,_),_,_) => k
  | .inr k => k

def side : Port κ → Bool
  | .inl (_,_,b) => b
  | .inr _ => false

variable [DecidableEq κ]

def ports (k : κ) : Finset (Port κ) := {x k,y k,X k,Y k,h k}

theorem ports_label {k : κ} {p : Port κ} (hp : p ∈ ports k) : labelOf p = k := by
  simp only [ports,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem ports_side {k : κ} {p : Port κ} (hp : p ∈ ports k) : side p = false := by
  simp only [ports,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem ports_disjoint {k l : κ} (hkl : k ≠ l) : Disjoint (ports k) (ports l) :=
  Finset.disjoint_left.mpr fun _ hp hp' => hkl ((ports_label hp).symm.trans (ports_label hp'))

variable [Fintype κ] (G : κ → Term V)

omit [DecidableEq κ] in
def slots : Finset (κ × Bool) :=
  Finset.univ.filter (fun i => i.2 = false ∨ (G i.1).double = true)

omit [DecidableEq κ] in
def diagram : Incidence V (κ × Bool) (Port κ) where
  occurrence := slots G
  vertex i := (G i.1).vertex i.2
  X := pin false
  Y := pin true
  copy := flipEmbedding
  separate := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hq
    simp [pin] at hj

theorem wire_form {p : Port κ} (hp : p ∈ (diagram G).wires) :
    ∃ i ∈ slots G, ∃ b, p = pin b i := by
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨i,hi,false,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨i,hi,true,rfl⟩

def layout : Layout (diagram G) κ where
  label := Prod.fst
  mask := ports
  disjoint _ _ h := ports_disjoint h
  first := by
    rintro ⟨k,b⟩ _
    cases b <;> simp [ports,x,y,X,Y,h,diagram,pin]
  second := by
    rintro ⟨k,b⟩ _
    cases b <;> simp [ports,x,y,X,Y,h,diagram,pin]
  free := by
    intro k
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,hq',rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨i,_,b,rfl⟩ := wire_form G hq'
    exact Bool.noConfusion (ports_side hp)

theorem pin_mem {i : κ × Bool} (hi : i ∈ slots G) (b : Bool) :
    pin b i ∈ (diagram G).wires := by
  cases b
  · exact Finset.mem_union_left _ ((Finset.mem_map' _).mpr hi)
  · exact Finset.mem_union_right _ ((Finset.mem_map' _).mpr hi)

theorem h_not_wire (k : κ) : h k ∉ (diagram G).wires := by
  intro hp
  obtain ⟨i,_,b,he⟩ := wire_form G hp
  simp [h,pin] at he

theorem x_wire (k : κ) : x k ∈ (diagram G).wires :=
  pin_mem G (i := (k,false)) (by simp [slots]) false

theorem y_wire (k : κ) : y k ∈ (diagram G).wires :=
  pin_mem G (i := (k,false)) (by simp [slots]) true

theorem X_wire {k : κ} (hd : (G k).double = true) : X k ∈ (diagram G).wires :=
  pin_mem G (i := (k,true)) (by simp [slots,hd]) false

theorem Y_wire {k : κ} (hd : (G k).double = true) : Y k ∈ (diagram G).wires :=
  pin_mem G (i := (k,true)) (by simp [slots,hd]) true

end Term

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
