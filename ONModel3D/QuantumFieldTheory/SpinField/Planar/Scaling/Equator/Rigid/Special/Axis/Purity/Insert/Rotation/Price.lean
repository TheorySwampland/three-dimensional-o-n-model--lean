module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed positive wall pays for either displacement of any entry.
No small difference estimate is required for the absolute bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Rotation

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

variable {s e L : ℝ}


private theorem shifted (X : Column g) (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ i j {e : ℝ} {v : Location}, 0 < e → 2*e < L/8 → ‖v‖ < L/2 →
      Table.Priced hν g.F g.p g.Q (Table.place v (Traction.scaled X.Δ e (X.table i j))) L B := by
  obtain ⟨C,hC,h⟩ := Traction.shifted_price hν
  have hM := X.templates.size.2.2.1
  exact ⟨C*(X.M/(L/8)^(3:ℝ)),by positivity,fun i j {e v} he he' hv =>
    h g.cluster hL hv (scaled_ball X.templates i j he he') (X.templates.price i j e he _ he')⟩

def point (X : Column g) (i j : Fin 3) {e : ℝ} (he : 0 < e) : Point U t (3*e) :=
  g.point g.follows_cell (by positivity) (scaled_ball X.templates i j he (by linarith))

theorem point_eq (i j : Fin 3) {e a b : ℝ} (he : 0 < e) (ha : 16*(3*e) < a) (hb : 16*(3*e) < b) :
    g.op hW g.cell (Traction.scaled X.Δ e (X.table i j)) a b =
      (point X i j he).op hν hW g.tends a b :=
  (g.point_op hW g.follows_cell (by positivity : 0 ≤ 3*e)
    (scaled_ball X.templates i j he (by linarith)) ha hb).symm

theorem moving (X : Column g) (hL : 0 < L) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i j {s : ℝ}, 0 < s → s < L/64 →
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ he : 0 < e, (point X i j he).Moving s L A B := by
  obtain ⟨B,hB,hb⟩ := shifted X hL
  refine ⟨B+B+1,B+1,by positivity,by positivity,fun i j {s} hs hsL => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with e he he₀
  have h₁ : 2*e < s := by linarith only [he.2]
  have he' : 2*e < L/8 := by linarith only [h₁,hsL,hL]
  let v := s • (QFTInfra.CFT.axis 0 : Location)
  have hv : ‖v‖ < L/2 := by
    rw [show ‖v‖ = s by
      unfold v
      rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg hs.le]]
    linarith only [hsL,hL]
  have hplus := hb i j he₀ he' hv
  have hminus := hb i j he₀ he' (show ‖-v‖ < L/2 by rw [norm_neg]; exact hv)
  have hh := hminus.add (hplus.smul (-1))
  rw [neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at hh
  obtain ⟨χ,hχ,hbelow,habove⟩ := g.track_pair hs (scaled_ball X.templates i j he₀ h₁)
  have hread : ∀ᶠ k in U, (point X i j he₀).read k =
      g.read g.cell (Traction.scaled X.Δ e (X.table i j)) k :=
    g.point_read g.follows_cell (by positivity : 0 ≤ 3*e)
      (scaled_ball X.templates i j he₀ (by linarith only [he₀]))
  have hsub (Z Y : Table) (k : ℕ) : g.read χ (Z-Y) k = g.read χ Z k - g.read χ Y k :=
    funext fun _ => map_sub (MvPolynomial.eval _) Z Y
  filter_upwards [hread,g.price hχ hL.le hh one_pos,g.price hχ hL.le hplus one_pos] with k hk hm hn
  rw [hsub,hbelow,habove] at hm
  rw [habove] at hn
  dsimp only
  rw [hk]
  exact ⟨hm,hn⟩

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
