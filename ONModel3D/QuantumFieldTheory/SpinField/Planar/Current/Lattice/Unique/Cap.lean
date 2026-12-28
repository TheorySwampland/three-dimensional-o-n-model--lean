module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Balance

/-!
# The cap of an exponential tends to zero

The symmetric approximation has a small left cap by the balance identity.
The error of the approximation is moved away from the plane, so the cap of
the original function is small as well.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {D : VectorKernel}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {T T' : Set (Point 2)} {κ κ' : ℝ}
    {k k' : Fin 3 → Point 2 → ℝ} {ζ : RealTest}
variable {m : ℕ} {c : Fin m → Point 2} {ψ : RealTest} {r B δ N : ℝ} {F G : Space μ}


/-- The cubes are only logarithmically smaller than the layer. -/
theorem size_power {t ρ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hρ : 0 < ρ) (hN : 0 ≤ N)
    (h : t ≤ N * (5 * ρ) * (1 + |Real.log t|)) :
    t * ρ ^ (-(4 / 5) : ℝ) ≤ (55 * N) ^ (4 / 5 : ℝ) * t ^ (1 / 25 : ℝ) := by
  have h₁ : (1 + |Real.log t|) * t ^ (1 / 10 : ℝ) ≤ 11 := by
    have h₂ := Real.abs_log_mul_self_rpow_lt t (1 / 10) ht ht₁ (by norm_num)
    have h₃ : t ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by norm_num)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)] at h₂
    norm_num at h₂
    norm_num at h₃ ⊢
    linarith only [h₂, h₃]
  have h₄ : t ^ (11 / 10 : ℝ) ≤ 55 * N * ρ := by
    calc
      t ^ (11 / 10 : ℝ) = t * t ^ (1 / 10 : ℝ) := by
        rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add ht, Real.rpow_one]
      _ ≤ N * (5 * ρ) * (1 + |Real.log t|) * t ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht.le _)
      _ = N * (5 * ρ) * ((1 + |Real.log t|) * t ^ (1 / 10 : ℝ)) := mul_assoc _ _ _
      _ ≤ N * (5 * ρ) * 11 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 55 * N * ρ := by ring
  have h₅ : t ^ (22 / 25 : ℝ) ≤ (55 * N) ^ (4 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) h₄ (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul ht.le, Real.mul_rpow (by positivity) hρ.le] at this
    norm_num at this ⊢
    exact this
  have h₆ : 0 < ρ ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hρ _
  have h₇ : t ^ (3 / 25 : ℝ) ≤ t ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
  rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, div_le_iff₀ h₆]
  calc
    t = t ^ (22 / 25 : ℝ) * t ^ (3 / 25 : ℝ) := by
      rw [← Real.rpow_add ht]
      norm_num
    _ ≤ (55 * N) ^ (4 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ) * t ^ (1 / 25 : ℝ) :=
      mul_le_mul h₅ h₇ (Real.rpow_nonneg ht.le _) (by positivity)
    _ = _ := by ring

/-- The cap of a function with symmetric approximations is small. -/
theorem exists_cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hD : Neutral K Δ D v)
    (hζ : HasCompactSupport ⇑ζ) (hs : ∀ x, ζ (flip 0 x) = ζ x) (hδ : 0 < δ)
    (hF : F ∈ regionSpace (Window.regular hν hS h).products {y | δ < y 0}) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → 4 * t.val ≤ δ →
      ∀ (m : ℕ) (c : Fin m → Point 2) (r : ℝ) (e : Equiv.Perm (Fin m)) (G : Space μ),
      Approximant (Window.regular hν hS h) h.reconstruction F t.val N r c e G →
      |smeared K (Window.regular hν hS h).products Δ v t (front ζ t.val) F| ≤
        C * t.val ^ (1 / 25 : ℝ) := by
  let hm := (Window.regular hν hS h).products
  obtain ⟨B, hB₀, hB⟩ := hζ.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨ψ, -, hψ₀, hψ₁, hin, hout, -⟩ := exists_symmetric_bump
  have hone (x) : |ψ x| ≤ 1 := (abs_of_nonneg (hψ₀ x)).trans_le (hψ₁ x)
  obtain ⟨κ, hκ₀, hκ⟩ := frozen_gradient hone hout ζ
  obtain ⟨C₀, hC₀, hsm⟩ := exists_small (hm := hm) hν hS h ht hD (B + 5)
  obtain ⟨C₁, hC₁, hleft⟩ := exists_left (hm := hm) hν hS h ht hD hζ
  obtain ⟨C₂, -, hf⟩ := front_density hζ
  let N' := N + ‖F‖
  have hN' : 0 ≤ N' := add_nonneg hN (norm_nonneg F)
  let E := 24 * (B + 5) ^ 2
  have hE : 0 < E := by positivity
  let d : Spacing := ⟨δ / 4, div_pos hδ (by norm_num)⟩
  let Q := (d.val ^ 2)⁻¹ * ((∑ i, ‖v i‖) * ‖F‖)
  have hQ : 0 ≤ Q := by positivity
  let A := (55 * N) ^ (4 / 5 : ℝ)
  have hA : 0 ≤ A := by positivity
  refine ⟨C₁ * N' + N + N * C₀ * κ * √E * A + C₀ * κ * E * N' + κ * E * Q + 1, by positivity,
    fun t ht₁ htδ m c r e G hG => ?_⟩
  have h₀ : 0 < t.val := t.property
  have hr := hG.arranged.positive
  have hrt := hG.thin
  have hr₁ : r ≤ 1 := by linarith only [hrt, hr, ht₁]
  let ρ : Spacing := ⟨r / 5, div_pos hr (by norm_num)⟩
  have hρ : ρ.val = r / 5 := rfl
  have hρt : ρ.val ≤ t.val := by linarith only [hρ, hrt, hr]
  let R : Set (Point 2) := {y | δ < y 0}
  let L : Set (Point 2) := {y | -t.val < y 0}
  let T := room (B + 5) r t.val c
  have hR : IsOpen R := half_open δ
  have hL : IsOpen L := half_open (-t.val)
  have hFL : F ∈ regionSpace hm L := regionSpace_mono hm (fun y hy => by
    have h₁ : δ < y 0 := hy
    change -t.val < y 0
    linarith only [h₁, hδ, h₀]) hF
  have hGL : G ∈ regionSpace hm L := regionSpace_mono hm (fun y hy => by
    have h₁ := (abs_le.mp (blocks_layer hG.arranged hy).le).1
    change -t.val < y 0
    linarith only [h₁, hr]) hG.carried
  have hnorm : ‖F - G‖ ≤ N' := (norm_sub_le F G).trans (by linarith only [hG.norm, show N' = N + ‖F‖ from rfl])
  have hstrip {s : Spacing} (hs : s.val ≤ t.val) : strip ζ t.val ⊆ clear L s := fun x hx =>
    half_clear (by linarith only [strip_left h₀ hx, hs])
  have hsmall : t.val ≤ t.val ^ (1 / 25 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge h₀ ht₁ (by norm_num : (1 / 25 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hroot : √t.val ≤ t.val ^ (1 / 25 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge h₀ ht₁ (by norm_num)
  have hdiff : |smeared K hm Δ v t (front ζ t.val) F - smeared K hm Δ v t (front ζ t.val) G| ≤
      C₁ * N' * t.val ^ (1 / 25 : ℝ) := by
    rw [← smeared_sub hν hS h hD hL hFL hGL (hf t.val) (hstrip le_rfl)]
    refine hleft t ht₁ _ (Submodule.sub_mem _ hFL hGL) N' hnorm fun Z hZ => ?_
    refine (hG.near Z (regionSpace_mono hm (fun y hy => left_beyond h₀ hG.arranged hy) hZ)).trans ?_
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg F)
  have hbal := even_balance hν hS h hD hζ hs hin hout hone h₀ hG.arranged hr₁ hG.carried hG.even
    (ρ := ρ) le_rfl
  rw [smeared_radius hν hS h hD hL hGL (hf t.val) (hstrip hρt) (hstrip le_rfl)] at hbal
  have hk : Density T κ (core ψ ζ r c t.val) :=
    core_density hin hout hG.arranged hr₁ h₀ hB (hκ m c r t.val hG.arranged)
  have hTR {s : Spacing} (hs : 3 * t.val + s.val ≤ δ) : T ⊆ clear R s := fun x hx =>
    half_clear (by linarith only [(abs_le.mp hx.2.1).2, hs])
  have hTρ : T ⊆ clear R ρ := hTR (by linarith only [hρt, htδ])
  have hTd : T ⊆ clear R d := hTR (by linarith only [show d.val = δ / 4 from rfl, htδ])
  have hTG : T ⊆ clear (blocks r c) ρ := room_clear le_rfl
  let V := R ∪ blocks r c
  have hV : IsOpen V := hR.union (blocks_open r c)
  have hTV : T ⊆ clear V ρ := fun x hx y hy => hy.elim (hTρ hx y) (hTG hx y)
  have hFV : F ∈ regionSpace hm V := regionSpace_mono hm Set.subset_union_left hF
  have hGV : G ∈ regionSpace hm V := regionSpace_mono hm Set.subset_union_right hG.carried
  have hvol : volume.real T ≤ E * t.val :=
    (slab_volume (T := T) (by positivity : 0 ≤ B + 5) (by positivity : 0 ≤ 3 * t.val)
      fun x hx => ⟨hx.1, hx.2.1⟩).trans_eq (by simp only [E]; ring)
  have hvol₀ : 0 ≤ volume.real T := measureReal_nonneg
  have h₁ : |smeared K hm Δ v ρ (core ψ ζ r c t.val) F| ≤ κ * E * Q * t.val ^ (1 / 25 : ℝ) := by
    rw [smeared_radius hν hS h hD hR hF hk hTρ hTd]
    refine (smeared_bound hν hS h hk).trans ?_
    calc
      _ ≤ κ * (E * t.val) * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol hκ₀.le) hQ
      _ ≤ κ * (E * t.val ^ (1 / 25 : ℝ)) * Q := by gcongr
      _ = _ := by ring
  have h₂ : |smeared K hm Δ v ρ (core ψ ζ r c t.val) (F - G)| ≤
      (N + N * C₀ * κ * √E * A + C₀ * κ * E * N') * t.val ^ (1 / 25 : ℝ) := by
    have hη : 0 ≤ N * √t.val := by positivity
    have h₃ := hsm ρ (hρt.trans ht₁) T κ _ (fun x hx => mem_closedBall_zero_iff.mpr hx.1) hk V hV hTV
      (F - G) (Submodule.sub_mem _ hFV hGV) _ hη fun Z hZ =>
        hG.near Z (regionSpace_mono hm (fun y hy => by
          obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
          have h₄ : ‖y - x‖ < r / 5 := ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
            fun j => coordinate_le (y - x) j).trans_lt hxy
          have h₅ := (le_abs_self _).trans (norm_le_pi_norm (y - x) 0)
          rw [Pi.sub_apply] at h₅
          refine ⟨?_, fun i => ?_⟩
          · linarith only [h₄, h₅, (abs_le.mp hx.2.1).2, hrt, hr]
          · have h₆ := norm_sub_norm_le (x - c i) (x - y)
            rw [show x - c i - (x - y) = y - c i by abel, norm_sub_rev x y] at h₆
            linarith only [h₆, h₄, hx.2.2 i, hr]) hZ)
    refine h₃.trans ?_
    have h₄ := size_power h₀ ht₁ ρ.property hN (by
      rw [show 5 * ρ.val = r by rw [hρ]; ring]
      exact hG.size)
    have h₅ : √(volume.real T) ≤ √E * √t.val := by
      rw [← Real.sqrt_mul hE.le]
      exact Real.sqrt_le_sqrt hvol
    have h₆ : √t.val * (ρ.val ^ (-(4 / 5) : ℝ) * √(volume.real T)) ≤ √E * (A * t.val ^ (1 / 25 : ℝ)) := by
      calc
        _ ≤ √t.val * (ρ.val ^ (-(4 / 5) : ℝ) * (√E * √t.val)) := by
          have := Real.rpow_nonneg ρ.property.le (-(4 / 5) : ℝ)
          gcongr
        _ = √E * ((√t.val * √t.val) * ρ.val ^ (-(4 / 5) : ℝ)) := by ring
        _ ≤ _ := by
          rw [Real.mul_self_sqrt h₀.le]
          exact mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg E)
    have h₇ : ρ.val ^ 2 ≤ 1 := pow_le_one₀ ρ.property.le (hρt.trans ht₁)
    have h₈ : C₀ * κ * ρ.val ^ 2 * volume.real T * ‖F - G‖ ≤
        C₀ * κ * 1 * (E * t.val ^ (1 / 25 : ℝ)) * N' := by
      have h₉ : volume.real T ≤ E * t.val ^ (1 / 25 : ℝ) :=
        hvol.trans (mul_le_mul_of_nonneg_left hsmall hE.le)
      gcongr
    have h₉ := mul_le_mul_of_nonneg_left hroot hN
    have h₁₀ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ N * C₀ * κ)
    linarith only [h₈, h₉, h₁₀]
  rw [smeared_sub hν hS h hD hV hFV hGV hk hTV] at h₂
  have hpos : 0 ≤ t.val ^ (1 / 25 : ℝ) := Real.rpow_nonneg h₀.le _
  rw [abs_le] at h₁ h₂ hdiff ⊢
  constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, hdiff.1, hdiff.2, hbal, hpos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
