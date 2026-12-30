module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Simulation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Endpoint

/-! Clipping and insertion are small for a net whose lengths stay below
a fixed part of the correlation length. The order of the moments is a
power of the depth, and it is fixed before the row and the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open MeasureTheory Critical NonGaussian Filter StatisticalMechanics

/-- For a large depth some order pays for all sizes of one table. -/
theorem eventually_order (W : Grid.Window) {k : ℕ} (hk : 4 ≤ (k:ℝ)) {a D q : ℝ}
    (ha : 0 ≤ a) (hD : 1 ≤ D) (hq : 0 ≤ q) {φ : ℕ → Prop} (hφ : ∀ᶠ L in atTop, φ L) :
    ∀ᶠ T : ℝ in atTop, ∃ L : ℕ, φ L ∧ Chain.Variation.ModestAt W k (L:ℝ) ∧ PriceAt k W L ∧
      ∀ M : ℝ, 1 ≤ M → M ≤ T → 4 * M ≤ Real.exp (L:ℝ) ∧ patchCapacity k * (4*M)^3 ≤ (L:ℝ) ∧
        Real.exp (-(L:ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)) := by
  let K := 64 * patchCapacity k + a + 4
  have hp := patchCapacity_pos k
  have hK : 4 ≤ K := by unfold K; linarith
  have ht : Tendsto (fun M : ℝ => ⌈K * M^3⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).const_mul_atTop
      (by linarith : 0 < K))
  filter_upwards [ht.eventually (hφ.and (((Chain.Variation.modest W hk).natCast_atTop).and
    (eventually_price (W := W) k)))] with T h
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨_,h₁,h₂,h₃,?_⟩
  intro M hM hMT
  have hl : K * M^3 ≤ (⌈K * T^3⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hM) hMT 3)
      (by linarith)).trans (Nat.le_ceil _)
  have hm : M ≤ M^3 := le_self_pow₀ hM (by norm_num)
  have hm₀ : 0 ≤ M := zero_le_one.trans hM
  have hz : 0 ≤ M^3 := pow_nonneg hm₀ 3
  have he : K * M^3 = 64 * patchCapacity k * M^3 + a * M^3 + 4 * M^3 := by unfold K; ring
  have hu := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hp.le) hz
  have hv := mul_le_mul_of_nonneg_left hm ha
  have hv' := mul_nonneg ha hm₀
  refine ⟨?_,?_,?_⟩
  · linarith only [Real.add_one_le_exp ((⌈K * T^3⌉₊ : ℕ) : ℝ),hl,he,hu,hv,hv',hm]
  · rw [mul_pow]
    linarith only [hl,he,hv,hv',hz]
  · have h₄ : 1 ≤ D * M ^ q := one_le_mul_of_one_le_of_one_le hD (Real.one_le_rpow hM hq)
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (le_mul_of_one_le_left (Real.exp_pos _).le h₄)
    linarith only [hl,he,hu,hv,hz]

/-- The estimates for one net of large depth in one row. -/
theorem estimates_on {W : Grid.Window} (he : Function.Even W.value) {k : ℕ}
    (hk : 4 ≤ (k:ℝ)) {d a P θ : ℝ} (ha : 0 < a) (hP : 1 ≤ P)
    (hu : Block.Uniform W k d a P θ) {φ : ℕ → Prop} (hφ : ∀ᶠ L in atTop, φ L) :
    ∃ ℓ₀ M₀ : ℝ, ∀ᶠ T : ℝ in atTop, ∃ L : ℕ, φ L ∧ ∀ M : ℝ, M₀ ≤ M → M ≤ T →
      ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ N : Nets, N.k = k → N.D = d →
      ∀ {h : ℕ → ℝ} {A : ℝ} {n m : ℕ}, 0 ≤ A → N.Scheduled h A n m → Mesh.depth A (h m) = M →
      Mesh.depth A (h m) ≤ 5/4 * Mesh.depth A (h n) →
      (∀ b, ℓ₀ ≤ N.length b ∧ N.length b * Thermal.m β ≤ θ) →
      ∀ D : ℝ, (∀ b, Chain.Report.Schedule β ν W N.k (N.length b) D L) →
      ∀ r : ℕ, 6 * N.reach ≤ r → 0 < r →
        let C := jointCoefficient k W (2 * P)
        N.ClipSmall W ν false (Mesh.depth A (h n)) (a/2/2) C (3+37) M ∧
        N.ClipSmall W ν true M (a/2/2) C (3+37) M ∧
        (Nets.WallSmall β N) W ν r (a/2/2) C (3+37) M := by
  obtain ⟨ℓ₀,M₀,hs⟩ := sector_of_uniform W hu
  have ho := eventually_order W hk (half_pos ha).le (show 1 ≤ 2*P by linarith)
    (show (0:ℝ) ≤ 3 by norm_num) hφ
  refine ⟨ℓ₀,max M₀ 90000,?_⟩
  filter_upwards [ho] with T hL
  obtain ⟨L,h₁,h₂,h₃,hall⟩ := hL
  refine ⟨L,h₁,?_⟩
  intro M hM₀ hMT
  obtain ⟨hM,hM'⟩ := max_le_iff.mp hM₀
  obtain ⟨h₄,h₅,h₆⟩ := hall M (by linarith only [hM']) hMT
  intro β ν hν N hNk hNd h A n m hA hN hMe hratio hℓ D hsch r hr hr'
  subst hNk hNd
  subst hMe
  let M := Mesh.depth A (h m)
  let E := P * M ^ (3:ℝ) * Real.exp (-(a * M))
  have hsep : SectorOn ν W N.k N.D {ℓ | ℓ₀ ≤ ℓ ∧ ℓ * Thermal.m β ≤ θ} M E := hs β ν hν M hM
  have hm := hN.one hA
  have hdl := hN.depth_lower hA
  have hdu := hN.depth_upper hA
  have hn : 65536 ≤ Mesh.depth A (h n) := by linarith only [hratio,hM']
  have hd (b) : M / 2 ≤ N.depth b ∧ N.depth b ≤ 4 * M :=
    ⟨(half_le_self (zero_le_one.trans hm)).trans (hdl b),hdu b⟩
  have hpatch := hsep N rfl rfl hN.comparable hℓ hd r hr
  obtain ⟨hx,hy⟩ := both_on N W hN hA hsep hℓ hn hratio
  obtain ⟨hE,h₇,hroot⟩ := sector_scale hP ha.le (by norm_num : (0:ℝ) ≤ 3) hm
  have hexp (b) : N.depth b ≤ Real.exp (L:ℝ) := (hdu b).trans h₄
  have hcount (b) : patchCapacity N.k * N.depth b ^ 3 ≤ (L:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (N.depth_one b)) (hdu b) 3)
      (patchCapacity_pos N.k).le).trans h₅
  have h₀ := inputAt_of_sector N W hν hN.comparable hr
    (fun b => (by linarith only [hdl b,hM'] : (65536:ℝ) ≤ N.depth b)) hE h₇ hsch h₂ hexp hcount hpatch
  exact pair_estimates N W hν hN hA he hr hr' (hsch true) h₃ hexp hcount
    (half_pos ha).le (by linarith : 0 ≤ 2*P) (by norm_num) hroot h₆ h₀ hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
