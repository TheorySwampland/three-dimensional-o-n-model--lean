module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Lex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near
import Mathlib.Tactic.Positivity

/-! In the physical model a mixed word has the active probability
times the product of the unused reference masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo mix mix_in mix_out)
open Meet.Reading (project)
open Real (log exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] {L : ℕ} {P : Sensor F 0 L} {K : F → Law C}
    {ν : ProbabilityMeasure Ω} {S W V U : Finset Site}

omit [Fintype F] in
theorem crop_zero (h : W ⊆ V) :
    crop (F := F) (z := 0) (W := W) (V := V) (by rwa [Tier.move_zero]) = project h := by
  funext x i
  exact congrArg x (Subtype.ext (zero_add i.val))

theorem page_project {p : Law (↥V → F)} {q : Law (↥W → F)} {h : W ⊆ V}
    (hp : Image p q (project h)) (K : F → Law C) (x : ↥V → F × C) (S : Finset Site) :
    page K V p x W S = page K W q (project h x) W S := by
  rw [← crop_zero h] at hp
  have he := hp.restricted_mass K (Prod.fst ∘ x) (Prod.snd ∘ x) S
  rw [crop_zero h,crop_zero h,Tier.move_zero,Tier.move_zero] at he
  rw [page,page,restrictedMass_all,he]
  rfl

def active (P : Sensor F 0 L) (K : F → Law C) (S : Finset Site)
    (σ : Ω) (i : Site) (x : F × C) :=
  if i ∈ S then (P.read σ i).mass x.1 else ((coarse P K).read σ i).mass x.2

theorem active_mass (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (x : ↥V → F × C) (S : Finset Site) :
    mixedMass (field ν P V) K (Prod.fst ∘ x) (Prod.snd ∘ x) S =
      ∫ σ, ∏ i, active P K S σ i.val (x i) ∂ν.toMeasure := by
  rw [mixedMass,field_average]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let g (i : ↥V) (f : F) := if i.val ∈ S then
    (if f = (x i).1 then (1:ℝ) else 0) else (K f).mass (x i).2
  refine (Law.array_factor (fun i : ↥V => P.read σ i.val) g).trans ?_
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ S
  · simp [Law.mean,g,active,hi]
  simp only [g,active,ite_eq_right hi]
  rfl

variable [Nonempty F] [Nonempty C]

def coin (F C : Type) [Fintype F] [Fintype C] (S : Finset Site) (i : Site) :=
  if i ∈ S then (Fintype.card C:ℝ)⁻¹ else (Fintype.card F:ℝ)⁻¹

theorem coin_pos (S : Finset Site) (i : Site) : 0 < coin F C S i := by
  unfold coin
  split <;> positivity

theorem mix_mass (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (x : ↥V → F × C) (S : Finset Site) :
    (field ν (mix P (coarse P K) S) V).mass x =
      mixedMass (field ν P V) K (Prod.fst ∘ x) (Prod.snd ∘ x) S * ∏ i : ↥V, coin F C S i.val := by
  rw [active_mass,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ S
  · rw [mix_in (mem_coe.mpr hi),active,coin,ite_eq_left hi,ite_eq_left hi]
  rw [mix_out (show i.val ∉ (S : Set Site) from hi),active,coin,ite_eq_right hi,ite_eq_right hi,mul_comm]

variable [MeasurableSpace F] [MeasurableSingletonClass F]

theorem mixed_log (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (h : W ⊆ V) (x : ↥V → F × C) (S : Finset Site) :
    log ((field ν (mix P (coarse P K) S) W).mass (project h x)) =
      page K V (field ν P V) x W S + ∑ i ∈ W, log (coin F C S i) := by
  have hc : 0 < ∏ i : ↥W, coin F C S i.val := prod_pos fun i _ => coin_pos S i.val
  rw [mix_mass,Real.log_mul (mixedMass_pos ..).ne' hc.ne',
    page_project (image_part ν P h),page,restrictedMass_all,
    Real.log_prod (fun i _ => (coin_pos (F := F) (C := C) S i.val).ne')]
  exact congrArg (_ + ·) (sum_attach W (fun i => log (coin F C S i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
