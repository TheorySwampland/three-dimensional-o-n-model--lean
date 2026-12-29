module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A conditional bridge with bounded mean adjacent entropy has
a finite empirical approximation with a uniform number of terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory Filter
open Recovery.Block.Compact (compact_integrable continuous_mean)

def threshold (C η : ℝ) := Real.exp (max 1 (4*(C+1)/η))

def count (C η : ℝ) : ℕ := ⌊(threshold C η ^ 2)^2 / (η/4)^2⌋₊ + 1

theorem count_pos (C η : ℝ) : 0 < count C η := Nat.succ_pos _

private theorem count_bound (C : ℝ) {η : ℝ} (hη : 0 < η) :
    (threshold C η ^ 2)^2 ≤ (count C η:ℝ) * (η/4)^2 := by
  refine (div_le_iff₀ (by positivity : 0 < (η/4)^2)).mp ?_
  unfold count
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

variable {Z U V W : Type}
    [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    [BorelSpace Z] [BorelSpace U] [BorelSpace V] [BorelSpace W]
    [CompactSpace Z] [CompactSpace U] [CompactSpace V] [CompactSpace W]
    [T2Space Z] [T2Space U] [T2Space V] [T2Space W]
    [SecondCountableTopology Z] [SecondCountableTopology U] [SecondCountableTopology V]
    [SecondCountableTopology W] [Nonempty V]

variable (σ : Measure Z) (α : Measure U) (β : Measure V) (γ : Measure W)
    [IsFiniteMeasure σ] [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ]

def combined (A : Z × U × V → ℝ) (B : Z × W × V → ℝ) (x : Z × (U × W) × V) :=
  A (x.1,x.2.1.1,x.2.2) * B (x.1,x.2.1.2,x.2.2)

def ends (p : Z × U → ℝ) (r : Z × W → ℝ) (x : Z × (U × W)) :=
  p (x.1,x.2.1)*r (x.1,x.2.2)

theorem approximate_mixture {s : Z → ℝ} {p : Z × U → ℝ} {q : Z × V → ℝ} {r : Z × W → ℝ}
    {A : Z × U × V → ℝ} {B : Z × W × V → ℝ}
    (hs : Continuous s) (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hA : Continuous A) (hB : Continuous B)
    (hs₀ : ∀ x, 0 ≤ s x) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) (hr₀ : ∀ x, 0 ≤ r x)
    (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ x, 0 ≤ B x)
    (hs₁ : (∫ z, s z ∂σ) = 1) (hp₁ : ∀ z, (∫ u, p (z,u) ∂α) = 1)
    (hq₁ : ∀ z, (∫ v, q (z,v) ∂β) = 1) (hr₁ : ∀ z, (∫ w, r (z,w) ∂γ) = 1)
    (hA₁ : ∀ z v, (∫ u, p (z,u)*A (z,u,v) ∂α) = 1)
    (hB₁ : ∀ z v, (∫ w, r (z,w)*B (z,w,v) ∂γ) = 1)
    {C η : ℝ} (hη : 0 < η)
    (hEA : conditionalEntropy σ α β s p q A ≤ C)
    (hEB : conditionalEntropy σ γ β s r q B ≤ C) :
    ∃ u : Z → Fin (count C η) → V, Measurable u ∧
      (∫ z, s z*(∫ x, ends p r (z,x)*|mean β q (combined A B) z x -
        sample (combined (cut (threshold C η) A) (cut (threshold C η) B)) z x (u z)|
        ∂α.prod γ) ∂σ) ≤ η := by
  let M := threshold C η
  let n := count C η
  let A' := cut M A
  let B' := cut M B
  let c := combined A' B'
  have hM : 1 < M := Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _))
  have hMp : 0 < M := zero_lt_one.trans hM
  have hA' : Continuous A' := hA.min continuous_const
  have hB' : Continuous B' := hB.min continuous_const
  have comb {L : Z × U × V → ℝ} {R : Z × W × V → ℝ} (hL : Continuous L) (hR : Continuous R) :
      Continuous (combined L R) :=
    (hL.comp (continuous_fst.prodMk (continuous_snd.fst.fst.prodMk continuous_snd.snd))).mul
      (hR.comp (continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  have hc := comb hA' hB'
  have hb (x : Z × (U × W) × V) : |c x| ≤ M^2 := by
    have he₁ : 0 ≤ A' (x.1,x.2.1.1,x.2.2) := le_min (hA₀ _) hMp.le
    have he₂ : 0 ≤ B' (x.1,x.2.1.2,x.2.2) := le_min (hB₀ _) hMp.le
    change |A' (x.1,x.2.1.1,x.2.2)*B' (x.1,x.2.1.2,x.2.2)| ≤ _
    rw [abs_of_nonneg (mul_nonneg he₁ he₂),pow_two]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) he₂ hMp.le
  have hd : Continuous (ends p r) :=
    (hp.comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (hr.comp (continuous_fst.prodMk continuous_snd.snd))
  have hdn (z : Z) (x : U × W) : 0 ≤ ends p r (z,x) := mul_nonneg (hp₀ _) (hr₀ _)
  have hd1 (z : Z) : (∫ x, ends p r (z,x) ∂α.prod γ) = 1 := by
    change (∫ x, p (z,x.1)*r (z,x.2) ∂α.prod γ) = _
    rw [integral_prod_mul (fun u => p (z,u)) (fun w => r (z,w)),hp₁,hr₁,one_mul]
  have hhalf : 0 < η/2 := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast (count_pos C η)
  have hv : (M^2)^2 ≤ (n:ℝ)*(η/2/2)^2 := by
    convert count_bound C hη using 2
    ring
  obtain ⟨u,hu,herr⟩ := empirical_family (α.prod γ) β (ends p r) q c hd hq hc
    hdn (fun _ _ => hq₀ _) hd1 hq₁ hb hhalf hn hv
  refine ⟨u,hu,?_⟩
  let err (z : Z) := ∫ x, ends p r (z,x)*|mean β q (combined A B) z x - sample c z x (u z)| ∂α.prod γ
  let T (z : Z) := ∫ x, ends p r (z,x)*|mean β q (combined A B) z x - mean β q c z x| ∂α.prod γ
  let S₁ (z : Z) := ∫ v, q (z,v)*(∫ a, p (z,a)*(A (z,a,v)-A' (z,a,v)) ∂α) ∂β
  let S₂ (z : Z) := ∫ v, q (z,v)*(∫ b, r (z,b)*(B (z,b,v)-B' (z,b,v)) ∂γ) ∂β
  have hcontT : Continuous T :=
    continuous_mean (hd.mul (((continuous_mean_family β q (combined A B) hq (comb hA hB)).sub
      (continuous_mean_family β q c hq hc)).abs))
  have hS {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      [CompactSpace X] (a : Measure X) [IsFiniteMeasure a] {p₀ : Z × X → ℝ}
      {K : Z × X × V → ℝ} (h₀ : Continuous p₀) (hK : Continuous K) :
      Continuous (fun z => ∫ v, q (z,v)*(∫ x, p₀ (z,x)*K (z,x,v) ∂a) ∂β) := by
    have hi : Continuous (fun x : (Z × V) × X => p₀ (x.1.1,x.2)*K (x.1.1,x.2,x.1.2)) :=
      (h₀.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hK.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
    exact continuous_mean (hq.mul (continuous_mean hi))
  have hcont₁ : Continuous S₁ := hS α hp (hA.sub hA')
  have hcont₂ : Continuous S₂ := hS γ hr (hB.sub hB')
  have htriangle (z : Z) : err z ≤ T z + η/2 := by
    have hsamp : Continuous (fun x => sample c z x (u z)) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    have hl : Continuous (fun x => mean β q (combined A B) z x) :=
      (continuous_mean_family β q (combined A B) hq (comb hA hB)).comp
        (continuous_const.prodMk continuous_id)
    have hm : Continuous (fun x => mean β q c z x) :=
      (continuous_mean_family β q c hq hc).comp (continuous_const.prodMk continuous_id)
    have hwd : Continuous (fun x => ends p r (z,x)) := hd.comp (continuous_const.prodMk continuous_id)
    have hi := compact_integrable (μ := α.prod γ) (hwd.mul (hl.sub hm).abs)
    have hj := compact_integrable (μ := α.prod γ) (hwd.mul (hm.sub hsamp).abs)
    calc
      _ ≤ ∫ x, ends p r (z,x)*|mean β q (combined A B) z x - mean β q c z x| +
          ends p r (z,x)*|mean β q c z x - sample c z x (u z)| ∂α.prod γ :=
        integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hdn z x) (abs_nonneg _))
          (hi.add hj) (.of_forall fun x => by
            change _ ≤ _ + _
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hdn z x))
      _ = T z + cost (α.prod γ) β (ends p r) q c z (u z) := integral_add hi hj
      _ ≤ _ := add_le_add le_rfl (herr z)
  have hT (z : Z) : T z ≤ S₁ z+S₂ z := by
    let A₀ := fun x : U × V => A (z,x.1,x.2)
    let B₀ := fun x : W × V => B (z,x.1,x.2)
    have hA₀' : Continuous A₀ := hA.comp (continuous_const.prodMk continuous_id)
    have hB₀' : Continuous B₀ := hB.comp (continuous_const.prodMk continuous_id)
    exact bridge_cut_error α β γ (hp.comp (continuous_const.prodMk continuous_id))
      (hq.comp (continuous_const.prodMk continuous_id)) (hr.comp (continuous_const.prodMk continuous_id))
      hA₀' hB₀' (fun _ => hp₀ _) (fun _ => hq₀ _) (fun _ => hr₀ _) (fun _ => hA₀ _)
      (fun _ => hB₀ _) (hA₁ z) (hB₁ z) hMp.le
  have hE₁ : (∫ z, s z*S₁ z ∂σ) ≤ (C+1)/Real.log M :=
    weighted_trim σ α β hs hp hq hA hs₀ hp₀ hq₀ hA₀ hs₁ hp₁ hq₁ hM hEA
  have hE₂ : (∫ z, s z*S₂ z ∂σ) ≤ (C+1)/Real.log M :=
    weighted_trim σ γ β hs hr hq hB hs₀ hr₀ hq₀ hB₀ hs₁ hr₁ hq₁ hM hEB
  have hsize : (C+1)/Real.log M ≤ η/4 := by
    apply (div_le_iff₀ (Real.log_pos hM)).mpr
    rw [show Real.log M = max 1 (4*(C+1)/η) from Real.log_exp _]
    have hx := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (4*(C+1)/η)) (show 0 ≤ η/4 by positivity)
    have he : η/4*(4*(C+1)/η) = C+1 := by field_simp
    exact le_trans he.ge hx
  have ha : Integrable (fun z => s z*S₁ z) σ := compact_integrable (hs.mul hcont₁)
  have hb' : Integrable (fun z => s z*S₂ z) σ := compact_integrable (hs.mul hcont₂)
  have hh := (compact_integrable (μ := σ) hs).mul_const (η/2)
  calc
    _ ≤ ∫ z, (s z*S₁ z+s z*S₂ z) + s z*(η/2) ∂σ :=
      integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (hs₀ z)
        (integral_nonneg fun x => mul_nonneg (hdn z x) (abs_nonneg _)))
        ((ha.add hb').add hh) (.of_forall fun z => by
          change s z*err z ≤ s z*S₁ z+s z*S₂ z+s z*(η/2)
          rw [← mul_add,← mul_add]
          exact mul_le_mul_of_nonneg_left ((htriangle z).trans (add_le_add (hT z) le_rfl)) (hs₀ z))
    _ = (∫ z, s z*S₁ z ∂σ) + (∫ z, s z*S₂ z ∂σ) + η/2 := by
      have he := integral_add (ha.add hb') hh
      simp only [Pi.add_apply] at he
      rw [he,integral_add ha hb',integral_mul_const,hs₁,one_mul]
    _ ≤ _ := by linarith only [hE₁.trans hsize,hE₂.trans hsize]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
