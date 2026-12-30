module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Swap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two predictions needed for the exchange of a stress entry and
a physical reading. The cost of the difference of the two time positions is
linear in their distance. -/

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
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Column

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

variable {s e L : ℝ}

theorem shifted (X : Column g) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ k {e s : ℝ}, 0 < e → e ≤ s → s < L/64 →
      Table.Priced hν g.F g.p g.Q (Table.place (s • QFTInfra.CFT.axis 0) (X.entry k e)) L B := by
  obtain ⟨C,hC,h⟩ := Traction.shifted_price hν
  have hM := X.templates.size.2.2.1
  refine ⟨C*(X.M/(L/8)^(3:ℝ)),by positivity,fun k {e s} he hes hsL => ?_⟩
  have h₁ : 2*e < L/8 := by linarith only [hL,hes,hsL]
  refine h g.cluster hL ?_ (X.clean k he h₁) (X.templates.price k 0 e he _ h₁)
  rw [norm_smul,QFTInfra.CFT.axis,Pi.norm_single,norm_one,mul_one,Real.norm_of_nonneg (he.le.trans hes)]
  linarith only [hsL,hL]

/-- The small-scale table as a reading in the box of radius 3e. -/
def point (X : Column g) (k : Fin 3) {e : ℝ} (he : 0 < e) : Point U t (3*e) :=
  g.point g.follows_cell (by positivity) (X.clean k he (by linarith))

theorem approx_point (k : Fin 3) {e a b : ℝ} (he : 0 < e) (ha : 16*(3*e) < a) (hb : 16*(3*e) < b) :
    X.approx hW k a b e = (X.point k he).op hν hW g.tends a b :=
  (g.point_op hW g.follows_cell (by positivity : 0 ≤ 3*e) (X.clean k he (by linarith)) ha hb).symm

theorem moving (X : Column g) (hL : 0 < L) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k {s : ℝ}, 0 < s → s < L/64 →
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ he : 0 < e, (X.point k he).Moving s L (A*s) B := by
  obtain ⟨A,hA,ha⟩ := X.walk hL
  obtain ⟨B,hB,hb⟩ := X.shifted hL
  refine ⟨A+1,B+1,by positivity,by positivity,fun k {s} hs hsL => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with e he he₀
  have h₁ : 2*e < s := by linarith only [he.2]
  have hes : e ≤ s := by linarith only [he.2,hs]
  obtain ⟨χ,hχ,hbelow,habove⟩ := g.track_pair hs (X.clean k he₀ h₁)
  have hread : ∀ᶠ i in U, (X.point k he₀).read i = g.read g.cell (X.entry k e) i :=
    g.point_read g.follows_cell (by positivity : 0 ≤ 3*e) (X.clean k he₀ (by linarith only [he₀]))
  have hsub (Z Y : Table) (i : ℕ) : g.read χ (Z-Y) i = g.read χ Z i - g.read χ Y i :=
    funext fun _ => map_sub (MvPolynomial.eval _) Z Y
  filter_upwards [hread,g.price hχ hL.le (ha k he₀ hes hsL) hs,
    g.price hχ hL.le (hb k he₀ hes hsL) one_pos] with i hi h₃ h₄
  rw [hsub,hbelow,habove] at h₃
  rw [habove] at h₄
  dsimp only
  rw [hi,add_mul,one_mul]
  exact ⟨h₃,h₄⟩

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
