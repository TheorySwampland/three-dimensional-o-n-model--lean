module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose the spatial exponents before the visit thresholds and the aperture calibration constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (cut dyadicCost dyadicCost_ge)
open Source.Insertion (drift coefficient)
open Source.Distant (proximity proximity_price capacity capacity_pos bulk bulk_pos ball_price exterior_sum)
open scoped Classical
variable {ρ β η γ E P Z : ℝ} {x y : Point 2} {i : Fin 3} {J : Site → ℝ}
    {Y : Site → ℝ} {s : Finset Site}
open Moment.Trial (Budget Length SourceData schedule stage hole source_zero coupled regular)
open Source.Expansion (affine)
variable {j : Site}
variable {R₀ C₀ : ℝ}

open Filter

set_option maxHeartbeats 950000 in
theorem supplied (hk : Optics.Constants ν K) (hr : Chart.plain K+1 ≤ B)
    (Y : Shell ν B G) (hσ : Y.σ ≤ 1/8)
    (hβ : β ∈ Ioc (0:ℝ) (1/100)) (ha : Target Y (2*β)) : Marked Y := by
  obtain ⟨C,hC,e₀,he₀,hf⟩ := ha
  have hm : 1 ≤ degree C := le_trans (by norm_num) (degree_ge hC)
  have h₀ := hβ.1
  refine ⟨β,h₀,degree C,hm,min e₀ (min (1/10000) (β/8)),by positivity,?_⟩
  intro e he p hp D hD
  have h₁ := he.2.trans (min_le_left ..)
  have h₂ := he.2.trans ((min_le_right ..).trans (min_le_left ..))
  have h₃ := he.2.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨U,hU,N,hN⟩ := hf e ⟨he.1,h₁⟩ p ⟨hp.1,hp.2.trans h₁⟩ D hD
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Trial.available Y D (Chart.price K))
  let t := max b (max reach (exp 2))
  have ht : exp 2 ≤ t := (le_max_right ..).trans (le_max_right ..)
  have hv : reach ≤ t := (le_max_left ..).trans (le_max_right ..)
  have hT : ∀ R ≥ t, Budget Y D (Chart.price K) R :=
    fun R hR => hb R ((le_max_left ..).trans hR)
  refine ⟨payment Y K U D C β t,le_max_left ..,N,?_⟩
  intro F h w M a q l m hM hh hP hW hd ρ L c x hx ω g hs hg J hj i
  subst ν
  have hem : Entry F Y w M a q p D l m e K β ρ L c x ω g :=
    ⟨hk,hr,hσ,hP,hW,hd,hh,by linarith only [h₂],⟨hp.1,hp.2.trans h₂⟩,hβ,
      by linarith only [hp.2,h₃],hs,hx,hg⟩
  refine hem.charge ht hv hT hU hC ?_ hj i
  intro z hz H hH h₁ h₂
  exact hN F rfl w M a q l m hM hP hW.domain hW.field hW.outer hW.tiny hW.extra
    (Chart.expense K L) (Chart.expense_one hk.price.1 hx.size) c (value F w ω) ω hem.source
    (field_decay hk hs hx hP.test hg hσ) z hz H hH h₁ h₂
    w.u ⟨hP.aperture.trans hP.inner,le_rfl⟩ w.v ⟨hP.aperture,hP.inner⟩

theorem marked (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A₀ ≥ (1:ℝ), ∀ {A : ℝ} {g : Primitive.Control}, A₀ ≤ A →
      ∀ S : Shell ν A g, S.σ ≤ 1/8 → Marked S := by
  obtain ⟨K,hK⟩ := Optics.constants hν
  have h₀ : 1 ≤ Chart.plain K+1 := le_add_of_nonneg_left (Chart.plain_pos hK.price.1).le
  refine ⟨Chart.plain K+1,h₀,?_⟩
  intro A g hA Y hσ
  have hB := h₀.trans hA
  obtain ⟨δ,hδ,hf⟩ := Asymmetric.both hν hB Y
  let β := min (1/200:ℝ) (δ/2)
  have hb : 0 < β := by unfold β; positivity
  have ht : 2*β ≤ δ := by linarith only [show β ≤ δ/2 from min_le_right ..]
  have hl : 2*β ≤ 1/100 := by linarith only [show β ≤ 1/200 from min_le_left ..]
  apply supplied hK hA Y hσ (β := β) ⟨hb,by linarith only [hl,hb]⟩
  exact result hν hB Y ⟨by positivity,hl⟩ (hf _ ⟨by positivity,ht⟩).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
