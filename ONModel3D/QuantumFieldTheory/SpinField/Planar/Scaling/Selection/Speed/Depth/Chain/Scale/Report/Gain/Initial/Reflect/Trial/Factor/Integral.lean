module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Factor.Cell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Marginalize a set of still unknown cells down to one cell. The
other cells contribute a smaller partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root.Block (tile region index)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L R : ℕ} {P : Sensor A 0 L} {T : Finset Site} {i : Site}

theorem density_eq (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) (i : Site) (σ : Ω) :
    density P x T i σ = rimWeight (tile 0 L i) (region 0 L (T.erase i)) σ *
      (P.read σ i).mass (x i) * total (region 0 L (T.erase i)) (chance P x (T.erase i)) σ /
        total (region 0 L T) (chance P x T) σ := by
  rw [density,siteLog,increment,sub_sub_eq_add_sub,Real.exp_sub,Real.exp_add,Real.exp_add,
    Real.exp_log (rimWeight_pos ..),Real.exp_log ((P.read σ i).positive _)]
  unfold load
  rw [Real.exp_log (total_pos (chance_bounded ..) (chance_pos _ _ _) _ _),
    Real.exp_log (total_pos (chance_bounded ..) (chance_pos _ _ _) _ _)]

theorem density_integral (P : Sensor A 0 L) (x : Site → A) (hi : i ∈ T)
    {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ : Ω, (∀ z, index 0 L z ∉ T.erase i → σ z = τ z) → F σ = F τ) (σ : Ω) :
    (∫ ξ, density P x T i (fillRegion (tile 0 L i) σ ξ) * F (fillRegion (tile 0 L i) σ ξ)
      ∂reference 2 (tile 0 L i)) =
      total (region 0 L T) (fun τ => F τ * chance P x T τ) σ /
        total (region 0 L T) (chance P x T) σ := by
  let V := tile 0 L i
  let D := region 0 L (T.erase i)
  have he : V ∪ D = region 0 L T := Carrier.region_split hi
  have hd : Disjoint V D := Carrier.region_away
  have hc (τ : Ω) : total D (fun z => F z * chance P x T z) τ =
      (F τ * (P.read τ i).mass (x i)) * total D (chance P x (T.erase i)) τ := by
    have eq : (fun z => F z * chance P x T z) =
        fun z => (F z * (P.read z i).mass (x i)) * chance P x (T.erase i) z := by
      funext z
      rw [chance,chance,mul_assoc,mul_prod_erase T (fun j => (P.read z j).mass (x j)) hi]
    rw [eq,total_pull (G := fun z => F z * (P.read z i).mass (x i)) (fun a b h => ?_)]
    exact congrArg₂ (· * ·) (hs a b fun u hu => h u (mt Block.mem_region.mp hu))
      (P.support i (x i) fun u hu => h u (disjoint_left.mp hd hu))
  have h₁ := total_union hd (hF.mul (chance_bounded P x T)) σ
  rw [he] at h₁
  rw [h₁,← integral_div]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  let τ := fillRegion V σ ξ
  have ht : total (region 0 L T) (chance P x T) τ = total (region 0 L T) (chance P x T) σ :=
    total_congr (fun z hz => dite_eq_right (fun h => hz (Block.tile_subset hi h))) _
  change density P x T i τ * F τ =
    rimWeight V D τ * total D (fun z => F z * chance P x T z) τ / _
  rw [hc,density_eq,ht]
  change rimWeight V D τ * _ * total D _ τ / _ * _ = _
  ring

theorem density_one (P : Sensor A 0 L) (x : Site → A) (hi : i ∈ T) (σ : Ω) :
    (∫ ξ, density P x T i (fillRegion (tile 0 L i) σ ξ) ∂reference 2 (tile 0 L i)) = 1 := by
  have h := density_integral P x hi one_bounded (fun _ _ _ => rfl) σ
  simpa only [mul_one,one_mul,div_self (total_pos (chance_bounded P x T) (chance_pos P x T) (region 0 L T) σ).ne'] using h

theorem density_resample [Nonempty A] (P : Sensor A 0 L) (y : Word A R) (hT : T ⊆ box R) (hi : i ∈ T)
    {F : Ω → ℝ} (hF : IsBoundedObservable F)
    (hs : ∀ σ τ : Ω, (∀ z, index 0 L z ∉ T.erase i → σ z = τ z) → F σ = F τ) (σ : Ω) :
    (∫ ξ, density P (extend y) T i (fillRegion (tile 0 L i) σ ξ) * F (fillRegion (tile 0 L i) σ ξ)
      ∂reference 2 (tile 0 L i)) = ∫ τ, F τ ∂(resample P y T σ).toMeasure := by
  rw [density_integral P _ hi hF hs]
  exact (resample_chance P (extend y) hT hF.1 σ).symm.trans (by rw [restrict_extend])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
