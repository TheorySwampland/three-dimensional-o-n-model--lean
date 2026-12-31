module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Sweep
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Charge
import UniqueCFT.Entropy.WordIntrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed observer outside a contact disk is approximated by one
sequence of matrix tests, valid for every latitude. This gives the
measurable majorant required by the sweep of the last strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc MeasureTheory
open Refined.Cell (Seam)
open Read (Detected detected_of_open measurable_mutual)
open Loop (patch)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {f : Frame} {e w b l t T : ℝ}

local notation "𝓜" => planeNet G.net

theorem measurable_gain {A B : patch → Set ℂ} {Y : VonNeumannAlgebra H}
    (m : Seamless 𝓜) (v : Vacuum x) (hy : Approximable Y)
    (ha : Detected A) (hb : Detected B) (hi : ∀ z, A z ⊆ B z)
    (hs : ∀ z, Seam 𝓜 (frontier (A z))) (hd : ∀ z, Apart (𝓜 (B z)) Y) :
    Measurable fun z => chargeAt x (𝓜 (A z)) (𝓜 (B z)) Y := by
  obtain ⟨S,hS⟩ := hy
  have hm (n : ℕ) : Measurable fun z => change x (S n) (𝓜 (A z)) (𝓜 (B z)) := by
    have hh (F : patch → Set ℂ) (h : Detected F) :
        Measurable fun z => mutualInfo x (S n) (𝓜 (F z)) :=
      measurable_mutual v.unit fun _ ht => h.fixed v.unit m ht _
    exact ((hh _ hb).sub (hh _ ha)).ennreal_ofReal
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro z
  have hx := m.planar.matrix _ ((hb.opened z).sdiff (isClosed_closure (s := A z)))
    ((hb.bounded z).subset sdiff_subset)
  have hp := m.planar.locality (show Disjoint (A z) (B z \ closure (A z)) from
    disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h))
  have hh := FiniteChain.arm_tendsto v.finite v.unit hx hS hp
    ((hd z).mono (m.planar.isotone (hi z)) le_rfl)
    ((hd z).mono (m.planar.isotone sdiff_subset) le_rfl)
  rwa [← gain_join m (ha.opened z) (hb.opened z) (hi z) (hs z)] at hh

theorem cut_open_on {p : patch → ℝ × ℝ} (f : Frame) (hp : Continuous p) (t : ℝ) :
    IsOpen {z : patch × ℂ | z.2 ∈ f.cut (p z.1) t} := by
  have h (a : patch → ℝ) (ha : Continuous a) :
      IsOpen {z : patch × ℂ | t < f.score (a z.1) (stereo z.2)} := by
    apply isOpen_lt continuous_const
    simp only [Frame.score,Frame.pole]
    exact (ha.comp continuous_fst).sub
      ((continuous_const.add ((ha.comp continuous_fst).smul continuous_const)).inner
        (stereo_continuous.comp continuous_snd))
  have hl : Continuous fun z : patch × ℂ => ⟪f.tangent,stereo z.2⟫ :=
    continuous_const.inner (stereo_continuous.comp continuous_snd)
  have h₁ := h _ hp.fst
  have h₂ := h _ hp.snd
  exact (h₁.inter h₂).union (((isOpen_lt hl continuous_const).inter h₁).union
    ((isOpen_lt continuous_const hl).inter h₂))

theorem bends_continuous (he : e^2 = 1) :
    Continuous (fun z : patch => bends e z.val.1 z.val.2) := by
  have h₁ (z : patch) : sin (z.val.1 + e*z.val.2) ≠ 0 :=
    ne_of_gt ((by norm_num : (0:ℝ) < 4/5).trans_le (seam_bounds he z.property.1 z.property.2).2)
  have h₂ (z : patch) : sin z.val.2 ≠ 0 := (Refined.Latitude.widths_sin z.property.2).ne'
  unfold bends bend
  fun_prop (disch := first | exact h₁ | exact h₂ | intro z; exact h₁ z | intro z; exact h₂ z)

theorem measurable_fee (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (he : e^2 = 1) (hf : -(3/4:ℝ) ≤ f.base 0) (hw : 2*w ≤ 1/100)
    (hy : Approximable (𝓜 (f.disk (2*w))).commutant) (b : ℝ) :
    AEMeasurable (fun z : ℝ × ℝ => f.fee x 𝓜 (bends e z.1 z.2) w b)
      (volume.restrict patch) := by
  let p := fun z : patch => bends e z.val.1 z.val.2
  have hc := cut_open_on f (bends_continuous he)
  have ho (w : ℝ) : IsOpen {z : patch × ℂ | z.2 ∈ f.disk w} :=
    (f.disk_open w).preimage continuous_snd
  have hs : IsOpen {z : patch × ℂ | z.2 ∈ f.outside (w/8)} :=
    (f.outside_open _).preimage continuous_snd
  have hb := f.disk_bounded hf hw
  have h₁ : Detected (fun z => f.lower (p z) w b) :=
    detected_of_open (((ho _).inter (hc 0)).inter (hs.union (hc b))) fun _ =>
      hb.subset fun _ h => h.1.1
  have h₂ : Detected (fun z => f.upper (p z) w b) :=
    detected_of_open ((ho _).inter ((hc 0).union ((ho _).inter (hc (-b))))) fun _ =>
      hb.subset inter_subset_left
  refine aemeasurable_restrict_of_measurable_subtype
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet patch) ?_
  refine measurable_gain m v hy h₁ h₂ (fun _ => f.lower_upper _ _ _)
    (fun _ => f.lower_rim m hr _ _ _) fun _ => ?_
  rw [Apart,VonNeumannAlgebra.commutant_commutant]
  exact m.planar.isotone inter_subset_left

variable [TopologicalSpace.SeparableSpace H]

theorem fee_allow (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (he : e^2 = 1)
    (hf : f.base = north) (hl : Duration l) (hw : w ∈ Biarc.small) (hp : 0 < w)
    (ht : t ∈ Ioc 0 (l/2)) {a : ℝ} (ha : 0 ≤ a)
    (h : (∫⁻ p in launch, f.full (ξ T) 𝓜 p w l) ≤ ENNReal.ofReal a) :
    Allow (fun z => f.fee (ξ T) 𝓜 (bends e z.1 z.2) w (Frame.width w t))
      (2^2 * ((2*t/l) * (2^2*a))) := by
  have hw' : 2*w ≤ 1/100 := by linarith only [hw.2]
  have hf' : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; norm_num [north,triple_zero]
  have hy := exterior_matrix m c hΩ (f.disk_open _) (f.disk_bounded hf' hw')
    (Frame.disk_nonempty hf (mul_pos two_pos hp))
  have ht' : 0 ≤ 2*t/l := div_nonneg (mul_nonneg zero_le_two ht.1.le) hl.size.1
  refine ⟨by positivity,_,measurable_fee m hr v he hf' hw' hy _,.of_forall fun _ => le_rfl,?_⟩
  refine (bends_integral he (fun p => f.fee (ξ T) 𝓜 p w (Frame.width w t))).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2^2),ENNReal.ofReal_mul ht',
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2^2),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((Frame.external_bound m c hΩ hr v hf hl hw hp ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h bot_le) bot_le)) bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
