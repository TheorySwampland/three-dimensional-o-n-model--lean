module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
import Mathlib.Tactic.Ring

/-! The single physical factor for a source at a given point converts
the measured word back to the original Euclidean kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

open Matrix

def conversion (δ : ℝ) (a : Spacing) (x : Point 2) :=
  (Atlas.unit (x-origin) / a.val)^δ

theorem conversion_pos (δ : ℝ) (a : Spacing) (x : Point 2) :
    0 < conversion δ a x := Real.rpow_pos_of_pos (div_pos (unit_pos _) a.property) _

theorem original (hf : Fit F)
    (hg : (legs c x a).Protected M.guard F.ratio.val)
    (hs : ∀ i, M.guard*(a i).val ≤ 1) (hx : Function.Injective x) :
    (∏ i, conversion p.δ (a i) (x i)) * globalAt p M (legs c x a) = p.K n c x := by
  let y := fun i => x i - origin
  have hy : Function.Injective y := fun _ _ e => hx (sub_left_inj.mp e)
  have hv := physical M p hf (plain c x a) hg (fun i => by erw [final c x a F.ratio.val i]; exact hs i)
    Atlas.north_norm y hy (fun i => (position c x a i).symm)
  have hk : p.K n c y = p.K n c x := by
    have h := (p.conformal n c x hx).1 1 (-origin) 1 (by simp) one_pos
    simpa only [one_mulVec,one_smul,Real.one_rpow,one_mul,y,sub_eq_add_neg] using h
  have ht (i : Fin n) :
      conversion p.δ (a i) (x i) * ((legs c x a).initialScale i ^ p.δ *
        Atlas.unit (y i) ^ (-p.δ)) = 1 := by
    change (Atlas.unit (y i)/(a i).val)^p.δ * _ = _
    rw [initial,Real.div_rpow (unit_pos _).le (a i).property.le,
      Real.rpow_neg (unit_pos _).le,← mul_assoc,div_mul_cancel₀ _
        (Real.rpow_pos_of_pos (a i).property _).ne',
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (unit_pos _) _).ne']
  change globalAt p M (legs c x a) = (∏ i : Fin n, (legs c x a).initialScale i ^ p.δ) *
    sphere p.K p.δ c y at hv
  rw [hv,sphere]
  erw [hk,← mul_assoc (∏ i : Fin n, (legs c x a).initialScale i ^ p.δ),← mul_assoc,
    ← prod_mul_distrib,← prod_mul_distrib]
  simp only [ht,prod_const_one,one_mul]

def source (δ : ℝ) (a : Spacing) (f : SpinTest 2) (c : Fin 2) (x : Point 2) :=
  conversion δ a x * f x c

theorem read_source (hf : Fit F)
    (hg : (legs c x a).Protected M.guard F.ratio.val)
    (hs : ∀ i, M.guard*(a i).val ≤ 1) (hx : Function.Injective x) (f : SpinTest 2) :
    globalAt p M (legs c x a) * ∏ i, source p.δ (a i) f (c i) (x i) =
      Moment.density p.K (fun _ => f) c x := by
  unfold source
  rw [prod_mul_distrib,← mul_assoc,mul_comm (globalAt _ _ _),original M c x a p hf hg hs hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
