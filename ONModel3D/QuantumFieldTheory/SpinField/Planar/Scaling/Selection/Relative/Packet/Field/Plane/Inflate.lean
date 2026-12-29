module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Even
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Refine
import Mathlib.Tactic.Positivity

/-! Re-express a centered table on a larger box. The same function
of the field is then read at a larger radius, so its radial norm
pays the ratio of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical MeasureTheory Reference Meet.Reading Stress
open Stress.Insertion.Radial (flow UnitRadius)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open NonGaussian (betaChi)
open Meet.Restart
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

private theorem read_refine {r R t : Spacing} {H Y : Field 2 → ℝ}
    (a : Annulus.Local r H) (b : Annulus.Local R Y) (he : H = Y)
    (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) :
    b.read v.system =
      flow (magneticExtension (normalizedKernel Q)) Δ t.val (a.read v.system) := by
  subst Y
  exact a.nested v.system (R := R) (t := t) hr ht

theorem inflate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {n N : ℕ} (hn : n ≤ N)
    (x : regular v.fixed) (hx : Localized n x) :
    ∃ f : (↥(box N) → A) → ℝ, (centered v x).val = (Hilbert.tests v.q).expand (box N) f ∧
      ‖(v.cylinder f).read v.system‖ ≤ (((n:ℝ)+1)/((N:ℝ)+1)) * (2 * ‖x.val‖) := by
  obtain ⟨g,hg⟩ := v.representative _ (centered_local v hx)
  have hs : box n ⊆ box N := cubes.increase (Nat.succ_le_succ hn)
  let f := g ∘ project hs
  refine ⟨f,hg.trans ((Hilbert.tests v.q).expand_refine hs g),?_⟩
  let t : Spacing := ⟨((n:ℝ)+1)/((N:ℝ)+1),
    show 0 < ((n:ℝ)+1)/((N:ℝ)+1) by positivity⟩
  have ht : UnitRadius t.val := ⟨t.property,
    (div_le_one (by positivity : (0:ℝ)<N+1)).mpr
      (add_le_add_left (by exact_mod_cast hn : (n:ℝ) ≤ N) 1)⟩
  have hr : (Model.ball n).val = (Model.ball N).val * t.val := by
    change 2*((n:ℝ)+1) = 2*((N:ℝ)+1)*(((n:ℝ)+1)/((N:ℝ)+1))
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (N:ℝ)+1 ≠ 0)]
  have he := mean_refine v.W hs (f := g) (g := f) fun _ => rfl
  rw [read_refine v (v.cylinder g) (v.cylinder f) he hr ht.2]
  exact (even v hν hS hp hQ _ g hg (centered_mean v x) (centered_even v x) ht).trans
    (mul_le_mul_of_nonneg_left (centered_norm v x) ht.1.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
