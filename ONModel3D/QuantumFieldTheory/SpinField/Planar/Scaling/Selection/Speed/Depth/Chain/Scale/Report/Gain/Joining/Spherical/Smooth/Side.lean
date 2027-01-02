module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Packet

/-! After relabelling, a suffix displacement reads the two packets with a common time offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})
    (hk : Conformal K Δ)

open Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift DistinctAxisProjections)
variable {n : ℕ} {i : Fin 3} {e : Equiv.Perm (Fin n)} {k : Fin n} {x : Config 2 n}

namespace Cut

variable (p : Cut i e k) (c : Fin n → Fin 2)

def lowPoint (x : Config 2 n) : Config 2 p.left := flip ∘ turn i p.b ∘ x ∘ p.lo

def highPoint (x : Config 2 n) : Config 2 p.right := turn i (p.b + p.δ) ∘ x ∘ p.hi

def low (hx : p.Good x) : Packet :=
  ⟨p.left,c ∘ p.lo,p.lowPoint x,
    (coordinateFieldMirror_reflect_isometry 0).injective.comp
      ((turn_injective i p.b).comp (hx.1.comp p.lo_inj)),fun j => by
        change 0 < flip (turn i p.b (x (p.lo j))) 0
        rw [flip_apply,ite_eq_left rfl,turn_at]
        exact neg_pos.mpr (sub_neg.mpr (hx.2.1 j))⟩

def high (hx : p.Good x) : Packet :=
  ⟨p.right,c ∘ p.hi,p.highPoint x,
    (turn_injective i _).comp (hx.1.comp p.hi_inj),fun j => by
      change 0 < turn i (p.b+p.δ) (x (p.hi j)) 0
      rw [turn_at]
      exact sub_pos.mpr (hx.2.2 j)⟩

private theorem label :
    Fin.append (c ∘ p.lo) (c ∘ p.hi) = c ∘ p.index := by
  funext j
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

private theorem config (hx : p.Good x) (t : ℝ) :
    axis (p.low c hx) (p.high c hx) (p.δ+t) =
      (turn i p.b ∘ configurationSuffixShift e i k.val t x) ∘ p.index := by
  change Fin.append (flip ∘ p.lowPoint x) (fun j => p.highPoint x j + time (p.δ+t)) = _
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    change flip (flip (turn i p.b (x (p.lo j)))) = _
    rw [flip_flip]
    exact (turn_low t x (p.below j) p.b).symm
  | right j =>
    rw [Fin.append_right]
    exact (turn_high t x (p.above j) p.b p.δ).symm

include hr hs hk in
theorem shifted (hx : p.Good x) {t : ℝ} (ht : 0 ≤ p.δ+t) :
    read K (p.low c hx) (p.high c hx) (p.δ+t) =
      K n c (configurationSuffixShift e i k.val t x) := by
  have ha := apart (p.low c hx) (p.high c hx) ht
  rw [p.config c hx t] at ha
  have hi : Function.Injective (configurationSuffixShift e i k.val t x) := by
    intro j l h
    obtain ⟨j,rfl⟩ := p.index.surjective j
    obtain ⟨l,rfl⟩ := p.index.surjective l
    exact congrArg p.index (ha (congrArg (turn i p.b) h))
  unfold read
  rw [p.config c hx t]
  change K (p.left+p.right) (Fin.append (c ∘ p.lo) (c ∘ p.hi)) _ = _
  erw [p.label c]
  exact (permute hr hs c ((turn_injective i p.b).comp hi) p.index).trans (turn_read _ hk c hi _ _)

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
