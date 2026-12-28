module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

/-! Weak magnetic localization from recovery of the actual vacuum
projection on each fixed magnetic test. Quadratic prediction errors
are decreased by a clipped perturbation as long as a test detects
a correlation of definite size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter Critical Uniqueness StatisticalMechanics
open CenterPlane (measurable_observed)
open scoped Topology

variable {X Y Z : Reading} {H : Set Site}

def squareLoss (X Y : Reading) : ℝ := ∫ σ, (X σ - Y σ)^2 ∂vacuum

private theorem square_valid (hx : Valid X) (hy : Valid Y) :
    Valid (fun σ => (X σ - Y σ)^2) := by
  refine ⟨(hx.1.sub hy.1).pow_const 2,fun σ => ⟨sq_nonneg _,?_⟩⟩
  change (X σ - Y σ)^2 ≤ 1
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((hx.gap hy).2 σ).2

private theorem square_le (hx : Valid X) (hy : Valid Y) : squareLoss X Y ≤ 1 := by
  have h := square_valid hx hy
  have hu := integral_mono (h.int vacuum) (integrable_const (1:ℝ)) fun σ => (h.2 σ).2
  simpa [squareLoss] using hu

private theorem close (hx : Valid X) (hy : Valid Y) (hz : Valid Z) :
    squareLoss X Z ≤ squareLoss X Y + 2 * loss vacuum Y Z := by
  have ha := (square_valid hx hy).int vacuum
  have hb := ((hy.gap hz).int vacuum).const_mul (2:ℝ)
  unfold squareLoss loss
  rw [← integral_const_mul,← integral_add ha hb]
  refine integral_mono ((square_valid hx hz).int vacuum) (ha.add hb) fun σ => ?_
  have he : |2 * X σ - Y σ - Z σ| ≤ 2 := by
    apply abs_le.mpr
    have hv := hx.2 σ
    have hw := hy.2 σ
    have hu := hz.2 σ
    constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2,hu.1,hu.2]
  have h₁ := (le_abs_self ((2*X σ-Y σ-Z σ)*(Y σ-Z σ))).trans
    ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right he (abs_nonneg _)))
  change (X σ - Z σ)^2 ≤ (X σ - Y σ)^2 + 2 * |Y σ - Z σ|
  linarith only [h₁]

theorem orthogonal (hx : Valid X) (hy : Valid Y) (hd : DependsOn Y H) :
    against X (predictOld H X) Y = 0 := by
  have hB := predictOld_valid H hx
  have hb : ∀ᵐ σ ∂vacuum, ‖Y σ‖ ≤ 1 :=
    .of_forall fun σ => by rw [Real.norm_eq_abs]; exact hy.abs σ
  have ha := (hx.int vacuum).mul_bdd hy.1.aestronglyMeasurable hb
  have he := Stiffness.Markov.integral_mul_condExp (hx.int vacuum)
    (measurable_observed hy.1 hd).stronglyMeasurable ha
  have h := he.trans (integral_congr_ae ((predictOld_eq H hx).mono fun σ hs =>
    congrArg (· * Y σ) hs))
  unfold against
  simp_rw [sub_mul]
  rw [integral_sub ha ((hB.int vacuum).mul_bdd hy.1.aestronglyMeasurable hb), h,sub_self]

private theorem contract (hx : Valid X) (hy : Valid Y) (hd : DependsOn X H) :
    squareLoss X (predictOld H Y) ≤ squareLoss X Y := by
  let Z := predictOld H Y
  have hz := predictOld_valid H hy
  have h₀ := orthogonal hy hx hd
  have h₁ := orthogonal hy hz (predictOld_on ..)
  have ha := against_int hy hz hx
  have hb := against_int hy hz hz
  have hc := (square_valid hx hy).int vacuum
  have he := integral_mono ((square_valid hx hz).int vacuum)
    (hc.add ((ha.sub' hb).const_mul 2)) fun σ => by
      change (X σ - Z σ)^2 ≤ (X σ - Y σ)^2 + 2 *
        ((Y σ - Z σ) * X σ - (Y σ - Z σ) * Z σ)
      linarith only [sq_nonneg (Y σ - Z σ)]
  rw [integral_add' hc ((ha.sub' hb).const_mul 2),integral_const_mul,
    integral_sub ha hb] at he
  unfold against at h₀ h₁
  rw [h₀,h₁,sub_self,mul_zero,add_zero] at he
  exact he

variable {I : Type*} (F G : Decision I)

def slide (s : ℝ) : Decision I where
  count := F.count + G.count
  label := Fin.append F.label G.label
  score := ⟨fun z => max 0 (min 1 (F.score (z ∘ Fin.castAdd G.count) +
    s * G.score (z ∘ Fin.natAdd F.count))), by
      apply continuous_const.max
      apply continuous_const.min
      exact (F.score.continuous.comp (continuous_pi fun _ => continuous_apply _)).add
        (continuous_const.mul (G.score.continuous.comp (continuous_pi fun _ => continuous_apply _)))⟩
  range _ := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem read_slide (s : ℝ) (z : I → ℝ) :
    (slide F G s).read z = max 0 (min 1 (F.read z + s * G.read z)) := by
  have ha : select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count = select F.label z := by
    funext i
    simp [select]
  have hb : select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count = select G.label z := by
    funext i
    simp [select]
  change max 0 (min 1 (F.score (select (Fin.append F.label G.label) z ∘ Fin.castAdd G.count) +
    s * G.score (select (Fin.append F.label G.label) z ∘ Fin.natAdd F.count))) = _
  rw [ha,hb]
  rfl

private theorem slide_le (x f g s : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1) :
    (x - max 0 (min 1 (f+s*g)))^2 ≤ (x - f)^2 - 2*s*((x-f)*g) + s^2 := by
  suffices h : (x - max 0 (min 1 (f+s*g)))^2 ≤ (x - (f+s*g))^2 by
    have h' := mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ hg.1 hg.2 (n := 2))
    linarith only [h,h']
  rcases le_total (f+s*g) 1 with h | h
  · rw [min_eq_right h]
    rcases le_total 0 (f+s*g) with h' | h'
    · rw [max_eq_right h']
    rw [max_eq_left h',sub_zero]
    exact pow_le_pow_left₀ hx.1 (by linarith only [h']) _
  rw [min_eq_left h,max_eq_right zero_le_one,← neg_sq,neg_sub,← neg_sq (x - (f+s*g)),neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith only [h]) _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {t : ℝ} {a : ι → Reading} {H R : ι → Set Site} {h : Realizes ν S p u Q}

private theorem gain (hx : Valid X) (hS : IsRawField S) (F G : Decision (Annulus t))
    (s : ℝ) (n : ℕ) (h : Realizes ν S p u Q) :
    squareLoss X ((slide F G s).lattice h n) ≤
      squareLoss X (F.lattice h n) - 2*s*against X (F.lattice h n) (G.lattice h n) + s^2 := by
  have hv := lattice_valid h hS F n
  have hw := lattice_valid h hS G n
  have hz := lattice_valid h hS (slide F G s) n
  have ha := (square_valid hx hv).int vacuum
  have hb := (against_int hx hv hw).const_mul (2*s)
  have hc : Integrable (fun _ : Spin => s^2) vacuum := integrable_const _
  have hh := integral_mono ((square_valid hx hz).int vacuum) ((ha.sub' hb).add hc) fun σ => by
    have he : (slide F G s).lattice h n σ =
        max 0 (min 1 (F.lattice h n σ + s * G.lattice h n σ)) :=
      read_slide F G s (Annulus.read t (Window.normalized h n σ))
    change (X σ - (slide F G s).lattice h n σ)^2 ≤ _
    rw [he]
    exact slide_le _ _ _ _ (hx.2 σ) (hw.2 σ)
  rw [integral_add' (ha.sub' hb) hc,integral_sub ha hb,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  exact hh

/-- The true conditional expectation of each fixed finite magnetic
reading can be recovered with finite magnetic windows on R. The
choice of windows may depend on the desired accuracy. -/
def Recovers (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (t : ℝ)
    (H R : ι → Set Site) : Prop :=
  ∀ F : Decision (Annulus t), Strong h l j t R
    (fun i => predictOld (H i) (F.lattice h (j i)))

private theorem repair (hp : Recovers h l j t H R) (hS : IsRawField S)
    (ha : ∀ i, Valid (a i)) (hd : ∀ i, DependsOn (a i) (H i))
    (F : Decision (Annulus t)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Decision (Annulus t), (∀ᶠ i in l, DependsOn (G.lattice h (j i)) (R i)) ∧
      ∀ᶠ i in l, squareLoss (a i) (G.lattice h (j i)) ≤
        squareLoss (a i) (F.lattice h (j i)) + δ := by
  obtain ⟨G,hG⟩ := hp F _ (half_pos hδ)
  refine ⟨G,hG.mono fun _ hi => hi.1,?_⟩
  filter_upwards [hG] with i hi
  have hf := lattice_valid h hS F (j i)
  have hg := lattice_valid h hS G (j i)
  exact (close (ha i) (predictOld_valid (H i) hf) hg).trans (add_le_add
    (contract (ha i) hf (hd i)) (by linarith only [hi.2]))

variable {U : Ultrafilter ι} {ε : ℝ}

private theorem sign (hε : 0 < ε) (v : ι → ℝ)
    (hb : ¬ ∀ᶠ i in (U : Filter ι), |v i| < ε) :
    ∃ s : ℝ, s^2 = ε^2 ∧ ∀ᶠ i in (U : Filter ι), ε^2 ≤ s * v i := by
  have hor := (not_eventually.mp hb).eventually.mono fun _ hi => le_abs.mp (le_of_not_gt hi)
  rcases Ultrafilter.eventually_or.mp hor with h₀ | h₁
  · exact ⟨ε,rfl,h₀.mono fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_left hi hε.le⟩
  exact ⟨-ε,neg_sq _,h₁.mono fun i hi => by
    have hu : ε ≤ -v i := by linarith only [hi]
    rw [sq,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hu hε.le⟩

theorem Recovers.weak (hp : Recovers h (U : Filter ι) j t H R) (hS : IsRawField S) :
    Weak h (U : Filter ι) j t H R := by
  intro a ha hd ε hε
  by_contra hbad
  have hsq := sq_pos_of_pos hε
  have step (n : ℕ) : ∃ F : Decision (Annulus t),
      (∀ᶠ i in (U : Filter ι), DependsOn (F.lattice h (j i)) (R i)) ∧
      ∀ᶠ i in (U : Filter ι),
        squareLoss (a i) (F.lattice h (j i)) ≤ 1 - n * ε^2 / 2 := by
    induction n with
    | zero =>
      let Z : Decision (Annulus t) := ⟨0,Fin.elim0,0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
      refine ⟨Z,.of_forall (fun _ _ _ _ => rfl),.of_forall fun i => ?_⟩
      simpa using square_le (ha i) (lattice_valid h hS Z (j i))
    | succ n ih =>
      obtain ⟨F,hF,he⟩ := ih
      have hb : ¬ ∀ G : Decision (Annulus t), ∀ᶠ i in (U : Filter ι),
          |against (a i) (F.lattice h (j i)) (G.lattice h (j i))| < ε :=
        fun ht => hbad ⟨F,hF,ht⟩
      obtain ⟨G,hG⟩ := not_forall.mp hb
      obtain ⟨s,hs,hv⟩ := sign hε _ hG
      obtain ⟨K,hK,hc⟩ := repair hp hS ha hd (slide F G s) (half_pos hsq)
      refine ⟨K,hK,?_⟩
      filter_upwards [he,hv,hc] with i h₁ h₂ h₃
      rw [Nat.cast_succ]
      linarith only [h₁,h₂,h₃,hs,gain (ha i) hS F G s (j i) h]
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε^2)
  obtain ⟨F,_,he⟩ := step n
  obtain ⟨i,hi⟩ := he.exists
  have hu : 0 ≤ squareLoss (a i) (F.lattice h (j i)) := integral_nonneg fun _ => sq_nonneg _
  linarith only [hu,hi,(div_lt_iff₀ hsq).mp hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
