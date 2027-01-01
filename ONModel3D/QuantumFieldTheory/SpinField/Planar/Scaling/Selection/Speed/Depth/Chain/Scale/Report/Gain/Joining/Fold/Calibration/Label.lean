module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Derive

/-! Changing the scale off the visit preserves a label and all its selected graph slots on the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reports

open Filter Meet Network
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {l : Filter ℕ} {a a' : ℕ → ℝ} {B D : ℕ} {H b : ℝ}
    {a₁ a₂ b₁ b₂ Δ β : ℝ} {c : κ → Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Eliminate.Label b₁ b₂ →₀ ℝ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Data (F : Flow.Frame κ) (a : ℕ → ℝ) (B : ℕ) :=
  ∀ q : Label F.size a B, Slot q.tone → Graph.Slot

def copy (U : Data F a B) (a' : ℕ → ℝ) : Data F a' B := fun q =>
  if e : a q.time = a' q.time then
    U ⟨q.time,q.tone,by simpa only [window,e] using q.active⟩
  else fun _ => ⟨0,0,0,0⟩

omit [Fintype κ] in
theorem copy_eq (U : Data F a B) (q : Label F.size a' B) (he : a q.time = a' q.time) :
    copy U a' q = U ⟨q.time,q.tone,by simpa only [window,he] using q.active⟩ := by
  rw [copy,dite_eq_left he]

omit [Fintype κ] in
theorem labels (U : Data F a B) (ha : a =ᶠ[l] a')
    (P : (s : ℕ) → (t : F.Tone) → (Slot t → Graph.Slot) → Prop)
    (hp : ∀ᶠ q : Label F.size a B in comap Label.time l, P q.time q.tone (U q)) :
    ∀ᶠ q : Label F.size a' B in comap Label.time l, P q.time q.tone (copy U a' q) := by
  apply eventually_comap.mpr
  filter_upwards [ha,eventually_comap.mp hp] with s he h q hq
  subst s
  rw [copy_eq U q he]
  exact h ⟨q.time,q.tone,by simpa only [window,he] using q.active⟩ rfl

def graph (Δ : ℝ) (c : κ → Eliminate.Label a₁ a₂ →₀ ℝ)
    (d : κ → Eliminate.Label b₁ b₂ →₀ ℝ) (β : ℝ)
    (U : Data F a B) (q : Label F.size a B) :=
  assemble Δ c d β q.tone (U q)

def Each (P : ℝ → Graph.Slot → Prop) (t : ℝ) (S : Graph.Assembly ℝ) :=
  ∀ i, ∀ j ∈ (S.piece i).slots, P t ((S.piece i).factor j)

omit [Fintype κ] in
theorem each (S : Label F.size a B → Graph.Assembly ℝ) (P : ℝ → Graph.Slot → Prop) :
    (∀ᶠ v : Graph.Place S in comap Graph.Place.time (comap Label.time l),
      P (a v.time.time) v.value) ↔
    (∀ᶠ q : Label F.size a B in comap Label.time l, Each P (a q.time) (S q)) := by
  constructor
  · intro h
    filter_upwards [eventually_comap.mp h] with q hq i j hj
    exact hq ⟨q,i,j,hj⟩ rfl
  intro h
  filter_upwards [tendsto_comap.eventually h] with v hv
  exact hv v.piece v.slot.val v.slot.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reports
end
