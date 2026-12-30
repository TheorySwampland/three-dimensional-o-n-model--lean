module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Cube.Scalar

/-! On the wall of a free cube the two changes of cutoff and the sum of
all insertions are exponentially small in a power of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open MeasureTheory Critical NonGaussian Filter StatisticalMechanics

variable (N : Nets) (W : Grid.Window) {β : ℝ} {ν : Grid.Law} {r : ℕ} {L M D q a : ℝ}

private theorem one_le_cubicFactor : 1 ≤ cubicFactor :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos) (le_max_left _ _)

/-- A change of cutoff that is small in the row has all moments in the
free cube, before any projection. -/
theorem clipping_cutoff (hν : Row β ν) (p : Part) (b : Bool)
    (hr : N.reach ≤ r) (hL : 1 ≤ L) (hle : L ≤ N.depth b) (hM : N.depth b ≤ 4 * M)
    (hm : 1 ≤ M) (hD : clipPrice N.k W ≤ D) (hq : 24 ≤ q)
    (hs : (∫ σ, |N.clipping W ν p b L σ| ∂ν.toMeasure) ≤
      N.intensity b * (D * M ^ q * Real.exp (-(a * M)))) :
    Cutoff β ν r (N.clipping W ν p b L) (N.intensity b) a D q M := by
  have hx := scalar_control N W hν p b hr hL hle hM
  have hy := scalar_control N W hν p b hr (N.depth_one b) le_rfl hM
  have hc := sub_control hx hy
  have hu : 2 * (Grid.Net.bound W N.k * (N.length b)⁻¹ ^ 3 * (4 * M) ^ 24) ≤
      N.intensity b * (D * M ^ q) :=
    (le_mul_of_one_le_left hc.nonneg one_le_cubicFactor).trans (N.clipPrice_le W b hm hD hq)
  have hp := hc.mono hu
  obtain ⟨hi,hb⟩ := hp.lp2 (Or.inr ⟨r,le_rfl,rfl⟩)
  exact ⟨hp.inBox,hi,hb,hs⟩

theorem settled_on {W : Grid.Window} (he : Function.Even W.value) {k : ℕ}
    (hk : 4 ≤ (k:ℝ)) {d a P θ γ c C : ℝ} (ha : 0 < a) (hP : 1 ≤ P)
    (hu : Block.Uniform W k d a P θ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hC : 0 < C)
    {φ : ℕ → Prop} (hφ : ∀ᶠ L in atTop, φ L) :
    ∃ ℓ₀ M₀ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∃ L : ℕ, φ L ∧ ∀ M : ℝ, M₀ ≤ M → M ≤ T →
      ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ N : Nets, N.k = k → N.D = d →
      ∀ {h : ℕ → ℝ} {A : ℝ} {n m : ℕ}, 0 ≤ A → N.Scheduled h A n m → Mesh.depth A (h m) = M →
      Mesh.depth A (h m) ≤ 5/4 * Mesh.depth A (h n) →
      (∀ b, ℓ₀ ≤ N.length b ∧ N.length b * Thermal.m β ≤ θ) →
      ∀ D : ℝ, (∀ b, Chain.Report.Schedule β ν W N.k (N.length b) D L) →
      ∀ r : ℕ, 6 * N.reach ≤ r → 0 < r → ReverseAt β ν r γ c C → ∀ p : Part,
        prediction β (N.clipping W ν p true (Mesh.depth A (h m)) -
          N.clipping W ν p false (Mesh.depth A (h n)) +
          total (2 * N.reach) (N.difference W ν p)) r ≤
        B * (Mesh.length h m)⁻¹ ^ 3 * Real.exp (-(Heat.rate γ c (a/2/2) * M ^ γ)) := by
  obtain ⟨ℓ₀,M₁,hs⟩ := estimates_on he hk ha hP hu hφ
  let D₀ := jointCoefficient k W (2 * P)
  have hD₀ : 0 ≤ D₀ := (jointCoefficient_pos W k (by linarith : 0 ≤ 2*P)).le
  let D₁ := comparisonPrice k W D₀
  have hD₁ : 0 < D₁ := comparisonPrice_pos W k D₀
  have ha' : 0 < a/2/2 := half_pos (half_pos ha)
  have hk₀ : 0 < k := by exact_mod_cast (by linarith : (0:ℝ) < k)
  obtain ⟨M₂,hw₀⟩ := eventually_atTop.mp
    (Heat.eventually_weights D₁ 40 hγ hγ' hc hC.le ha')
  refine ⟨ℓ₀,max M₁ (max M₂ 1),Root.coefficient k D₁,(Root.coefficient_pos hk₀ hD₁.le).le,?_⟩
  filter_upwards [hs] with T hL
  obtain ⟨L,h₁,h₂⟩ := hL
  refine ⟨L,h₁,?_⟩
  intro M hM₀ hMT
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hM₀
  obtain ⟨hm₃,hM⟩ := max_le_iff.mp hm₂
  have hw := hw₀ M hm₃
  intro β ν hν N hNk hNd h A n m hA hN hMe hratio hℓ D hsch r hr hr' hrev p
  subst hNk
  obtain ⟨hx,hy,hz⟩ := h₂ M hm₁ hMT β ν hν N rfl hNd hA hN hMe hratio hℓ D hsch r hr hr'
  subst hMe
  have hle : D₀ ≤ D₁ := price_le W N.k D₀
  have hclip : clipPrice N.k W ≤ D₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hdl := hN.depth_lower hA
  have hdu := hN.depth_upper hA
  have hq : (3:ℝ)+37 ≤ 40 := by norm_num
  have h1n := Mesh.depth_one hA (hN.adjacent.fine.trans_le hN.adjacent.decrease) hN.adjacent.coarse
  have hreach : N.reach ≤ r := by omega
  have hf := clipping_cutoff N W hν p true hreach (hN.one hA) (hdl true) (hdu true) hM hclip
    (by norm_num) (hy.mono hM hD₀ le_rfl hle hq p)
  have hg := clipping_cutoff N W hν p false hreach h1n
    ((hN.adjacent.depth_le hA).trans (hdl false)) (hdu false) hM hclip
    (by norm_num) (hx.mono hM hD₀ le_rfl hle hq p)
  have hz' := WallSmall.mono hz hM hD₀ le_rfl hle hq
  have hpalm (b) := palmEstimate N W hν hN.comparable p b (by omega : 2 * N.reach ≤ r) hdu he hM
    (le_max_left _ _) (by norm_num) (hz' p b)
  have hb := (Nets.pair_bound N W p hN.coarse hN.fine hN.adjacent hr' hM hD₁.le hν hrev hw
    hf hg hpalm).1
  have ht := total_difference N W (fun b => (hpalm b).plan)
  rw [total_difference_eq N W p hreach] at ht
  rw [total_difference_eq N W p (by omega : N.reach ≤ 2 * N.reach)]
  dsimp only at hb ht
  rw [← ht] at hb
  refine le_trans ?_ hb
  have hm₁ := (hpalm true).restored (N.intensity true)
  have hm₂ := (hpalm false).restored (N.intensity false)
  have hT : Measurable (total N.reach (N.difference W ν p)) := by rw [ht]; exact hm₁.1.sub hm₂.1
  have hT' : Integrable (total N.reach (N.difference W ν p)) (freeCube β r).toMeasure := by
    rw [ht]; exact hm₁.2.sub hm₂.2
  have hs := prediction_sub_le_of_integrable hr'
    (hf.localize.measurable.sub hg.localize.measurable) (hT.const_smul (-1:ℝ))
    ((hf.second.integrable (by norm_num)).sub (hg.second.integrable (by norm_num)))
    (hT'.smul (-1:ℝ))
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,sub_neg_eq_add] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
