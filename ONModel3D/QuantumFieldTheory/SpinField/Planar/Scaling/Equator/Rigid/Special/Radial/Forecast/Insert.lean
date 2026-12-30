module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radius of the input box need only converge along the chosen
ultrafilter. First fit all marks around a larger empty central box,
then replace it by the given local observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap.Traction
open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Detection.Mixing.Purify (constant bounded_constant constant_price)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction (boxWord)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {φ : RealTest}
    {Q : FieldLaw 2} {R B D A : ℝ} {m : Mesh ν F φ Q R} {X : ℕ → Observable}
    {u : Ultrafilter ℕ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}
    {r q : ℕ → ℕ}

theorem input_one (m : Mesh ν F φ Q R) (hR : 0 < R) :
    Input m (fun _ => constant 1) 1 := by
  refine ⟨.of_forall fun _ => bounded_constant 1,.of_forall fun _ _ _ _ => rfl,?_⟩
  filter_upwards [m.positive hR] with i hi
  exact (constant_price hi 1).trans_eq abs_one

private theorem replace {k d s : ℕ} {Y : Observable} (w : Motion.Front n d (constant 1))
    (hi : w.inside s) (hk : 2 ≤ k) (hd : k ≤ d) (hY : IsBoundedObservable Y)
    (hs : DependsOn Y (box k : Set Site)) :
    ∃ v : Motion.Front n k Y, v.inside s ∧ v.total = Y * w.total ∧
      ∀ i : Fin n, v.read i.succ = w.read i.succ ∧ v.radius i.succ = w.radius i.succ := by
  let c : Fin (n+1) → ℕ := Fin.cons k (fun i => w.radius i.succ)
  let Z : Fin (n+1) → Observable := Fin.cons Y (fun i => w.read i.succ)
  have hc (i) : c i ≤ w.radius i := by
    cases i using Fin.cases with
    | zero => simpa only [c,Fin.cons_zero,w.size] using hd
    | succ i => exact le_rfl
  have hb (i) : IsBoundedObservable (Z i) := by
    cases i using Fin.cases with
    | zero => exact hY
    | succ i => exact w.finite i.succ
  have hl (i) : DependsOn (Z i) (box (c i) : Set Site) := by
    cases i using Fin.cases with
    | zero => exact hs
    | succ i => exact w.localize i.succ
  have hn (i) : 2 ≤ c i := by
    cases i using Fin.cases with
    | zero => exact hk
    | succ i => exact w.steps i.succ
  have ha : Planar.Stress.Fixed.Gap.Compact.ApartAt w.center c := by
    intro i j hij
    have h₁ : (c i:ℝ) ≤ w.radius i := by exact_mod_cast hc i
    have h₂ : (c j:ℝ) ≤ w.radius j := by exact_mod_cast hc j
    linarith only [h₁,h₂,w.apart hij]
  refine ⟨⟨w.center,c,Z,w.first,rfl,rfl,hb,hl,hn,ha⟩,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
  · intro i
    exact (Finset.map_subset_map.mpr
      (Critical.Cut.box_subset (Nat.mul_le_mul_left 4 (hc i)))).trans (hi i)
  funext σ
  change boxWord w.center Z σ = Y σ * boxWord w.center w.read σ
  rw [boxWord,boxWord,Fin.prod_univ_succ,Fin.prod_univ_succ,w.first,w.near]
  change Y (QFTInfra.Lattice.MaximalCorrelation.translate 0 σ) * _ = Y σ * (1 * _)
  have hz : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext i
    change σ (0+i) = σ i
    rw [zero_add]
  rw [hz,one_mul]
  rfl

theorem load (hν : IsFreeBoundaryState betaChi ν) (hu : (u : Filter ℕ) ≤ atTop)
    (hR : 0 < R) (hr : ∀ᶠ i in u, 2 ≤ r i ∧ r i ≤ m.radius i)
    (hX : Thermal.Exclusion.Detection.Mixing.Priced ↑u r X A)
    (q : ℕ → ℕ) (hq : Tendsto (fun i => (m.spacing i).val * (q i:ℝ)) atTop (𝓝 D))
    (hD : 4*R < D) {v : Fin n → Point 2} {d P B : Fin n → ℝ} {Z : Fin n → Table}
    (ha : Apart R v d Z) (hi : ∀ j, ‖v j‖ + 4*d j < D)
    (hp : ∀ j, Priced hν F φ Q (Z j) (d j) (P j)) (hb : ∀ j, P j < B j) :
    ∀ᶠ i in u, ∃ w : Motion.Front n (r i) (X i), w.inside (q i) ∧
      (∀ k, prediction (w.read k.succ) (w.radius k.succ) ≤ B k) ∧
      w.total = X i * m.read hν (∏ k, place (v k) (Z k)) i := by
  have h := Window.load_at hν hR (input_one m hR) q hq hD ha hi hp hb
  filter_upwards [h.filter_mono hu,hr,hX] with i hi hr hx
  obtain ⟨w,hw,hb',he⟩ := hi
  obtain ⟨w',hw',he',hr'⟩ := replace w hw hr.1 hr.2 hx.1 hx.2.1
  refine ⟨w',hw',fun k => ?_,?_⟩
  · rw [(hr' k).1,(hr' k).2]
    exact hb' k
  rw [he',he,show constant 1 = (1:Observable) from rfl,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
