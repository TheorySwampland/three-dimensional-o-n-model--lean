module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Profile

/-!
# Mirror pairs next to a vanishing folded word

A finite combination of words which is folded and positive on the lattice,
and has the value zero, keeps this value when mirror pairs are inserted. The
pairs are first averaged over small cubes and then released to their points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Construction.Displacement.Fold (Positive)
open Lattice.Bound (Base)
open Scaling.Collision (cell)
open Functional (Word mirror flip)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b m n : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ} {ι : Type} [Fintype ι]

/-- A finite combination of heads with common labels. -/
def heads (z : Spacing → Spacing) (r : ℕ → ℕ) (c : ι → ℝ) (l : Fin n → Base)
    (s : ι → ℕ → Fin n → Site) (j : ℕ) : Observable := ∑ e, c e • head z (r j) l (s e j)

theorem ratio_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    {κ : Type*} (s : Finset κ) (c : κ → ℝ) {Z : κ → ℕ → Observable} {j : ℕ}
    (hZ : ∀ e ∈ s, IsBoundedObservable (Z e j)) :
    ratio ν a b r h (fun j => ∑ e ∈ s, c e • Z e j) j = ∑ e ∈ s, c e * ratio ν a b r h (Z e) j := by
  have hf := far_bounded ν a b (r j) (h j)
  have hi (e) (he : e ∈ s) : Integrable
      (fun σ => c e * (Z e j σ * far ν a b (r j) (h j) σ)) ν.toMeasure :=
    (((hZ e he).mul hf).integrable ν).const_mul (c e)
  have hs : (∫ σ, (∑ e ∈ s, c e • Z e j) σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) =
      ∑ e ∈ s, c e * ∫ σ, Z e j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ hi]
    simp only [integral_const_mul]
  unfold ratio
  rw [hs, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => mul_div_assoc _ _ _

theorem head_bounded (z : Spacing → Spacing) (r : ℕ) (l : Fin n → Base) (s : Fin n → Site) :
    IsBoundedObservable (head z r l s) := by
  have h : ∀ t : Finset (Fin n), IsBoundedObservable (∏ k ∈ t,
      QFTInfra.LatticeMaximalCorrelation.shift (s k) (slot z r (l k))) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact .of_continuous continuous_const
    | @insert k t hk ih =>
      rw [Finset.prod_insert hk]
      exact ((slot_bounded z r (l k)).translate (s k)).mul ih
  exact h Finset.univ

theorem pairs_bounded (z : Spacing → Spacing) (r : ℕ) (i : Fin m → Fin 2) (x : Fin m → Site) :
    IsBoundedObservable (pairs z r i x) := by
  refine .of_continuous ?_
  have he : pairs z r i x = fun σ => ∏ k, ((z (mesh r)).val ^ 2 • overlap (i k) (x k)) σ :=
    funext fun σ => Finset.prod_apply _ _ _
  rw [he]
  exact continuous_finsetProd _ fun k _ => (overlap_continuous (i k) (x k)).const_smul _

/-- The second-order bound near the points p, in small cubes. -/
def SecondOrder (z : Spacing → Spacing) (r : ℕ → ℕ) (T : ℕ → Observable) (i : Fin m → Fin 2)
    (p : Config 2 m) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (κ ε : ℝ) (K : ℕ), 0 < κ → 2 ≤ K → ε ≤ ε₀ → ∃ (N : ℕ) (B : ℝ), 2 ≤ N ∧
    ∀ᶠ j in atTop, ∀ c : Fin m → Site, (∀ k, Placed K (r j) ⌊κ * r j⌋₊ (c k) ∧
      ∀ v ∈ box ⌊κ * r j⌋₊, dist (position (mesh (r j)) (c k + v)) (p k) ≤ ε) →
        DependsOn (T j * smears z (r j) ⌊κ * r j⌋₊ c i ^ 2) (box (N * r j) : Set Site) ∧
          prediction (T j * smears z (r j) ⌊κ * r j⌋₊ c i ^ 2) (N * r j) ≤ B

/-- Inserting mirror pairs keeps the value zero. -/
theorem heads_vanish (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hm : Moves ν z a b r h) (c : ι → ℝ) (l : Fin n → Base)
    {q : ι → Config 2 n} {s : ι → ℕ → Fin n → Site}
    (hs : ∀ e, Tendsto (fun j => position (mesh (r j)) ∘ s e j) (hyperfilter ℕ) (𝓝 (q e)))
    (i : Fin m → Fin 2) {p : Config 2 m} (hp : ∀ k, 0 < p k 0)
    (hi : ∀ e, Function.Injective (Fin.append (q e) (Fin.append p fun k => mirror (p k))))
    (hT : ∀ᶠ j in atTop, Positive (heads z r c l s j))
    (h₀ : ∑ e, c e * functional ν z a b r h (Functional.word l (q e)) = 0)
    (hB : SecondOrder z r (heads z r c l s) i p) :
    ∑ e, c e * functional ν z a b r h (full l (q e) i p) = 0 := by
  classical
  set L := ∑ e, c e * functional ν z a b r h (full l (q e) i p) with hL
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  let F (j : ℕ) (x : Fin m → Site) : ℝ :=
    ratio ν a b r h (fun j => heads z r c l s j * pairs z (r j) i x) j
  have hF (x : ℕ → Fin m → Site)
      (hx : Tendsto (fun j => position (mesh (r j)) ∘ x j) (hyperfilter ℕ) (𝓝 p)) :
      Tendsto (fun j => F j (x j)) (hyperfilter ℕ) (𝓝 L) := by
    have hh := tendsto_finsetSum Finset.univ fun e _ =>
      (head_moves hm l i (hi e) (hs e) hx).const_mul (c e)
    refine hh.congr fun j => ?_
    rw [← ratio_sum ν a b r h Finset.univ c fun e _ =>
      (head_bounded z (r j) l (s e j)).mul (pairs_bounded z (r j) i (x j))]
    unfold F ratio
    simp only [heads, Finset.sum_mul, smul_mul_assoc]
  have hinj (e : ι) : Function.Injective (q e) := fun x y hxy =>
    Fin.castAdd_injective n (m + m) (hi e (by simpa only [Fin.append_left] using hxy))
  have hT₀ : Tendsto (ratio ν a b r h (heads z r c l s)) (hyperfilter ℕ) (𝓝 0) := by
    have hh := tendsto_finsetSum Finset.univ fun e _ =>
      (hm l (q e) (hinj e) (s e) (hs e)).const_mul (c e)
    rw [h₀] at hh
    refine hh.congr fun j => ?_
    exact (ratio_sum ν a b r h Finset.univ c (Z := fun e j => head z (r j) l (s e j))
      fun e _ => head_bounded z (r j) l (s e j)).symm
  have hsmall (δ : ℝ) (hδ : 0 < δ) : |L| ≤ δ := by
    obtain ⟨ε₁, hε₁, hu⟩ := uniform_near hF hδ
    obtain ⟨ε₀, hε₀, hb⟩ := hB
    obtain ⟨d, hd, hd₀⟩ : ∃ d : ℝ, (∀ k, d ≤ p k 0) ∧ 0 < d := by
      have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k, d ≤ p k 0 :=
        eventually_all.mpr fun k => mem_of_superset (Ioc_mem_nhdsGT (hp k)) fun x hx => hx.2
      exact (h₁.and self_mem_nhdsWithin).exists
    obtain ⟨κ, K, hκ, -, hK, hpl⟩ := placed_near (P := ‖p‖) hd₀ (norm_nonneg p)
      (lt_min hε₁ hε₀)
    obtain ⟨N, B, hN, hbd⟩ := hb κ (min ε₁ ε₀) K hκ hK (min_le_right _ _)
    let ρ (j : ℕ) := ⌊κ * r j⌋₊
    let C (j : ℕ) (k : Fin m) := cell (mesh (r j)) (p k)
    let Q (j : ℕ) := smears z (r j) (ρ j) (C j) i
    have hplace : ∀ᶠ j in atTop, ∀ k, Placed K (r j) (ρ j) (C j k) ∧ ∀ v ∈ box (ρ j),
        dist (position (mesh (r j)) (C j k + v)) (p k) ≤ min ε₁ ε₀ := by
      filter_upwards [hr.eventually hpl] with j hj k
      exact hj (p k) (hd k) (norm_le_pi_norm p k)
    have hq : ∀ᶠ j in atTop, DependsOn ((heads z r c l s * Q ^ 2) j) (box (N * r j) : Set Site) ∧
        prediction ((heads z r c l s * Q ^ 2) j) (N * r j) ≤ B := by
      filter_upwards [hbd, hplace] with j h₁ h₂
      exact h₁ (C j) h₂
    have hz := ratio_mul_tendsto he hν ht hN hT
      (fun j => smears_continuous z (r j) (ρ j) (C j) i)
      (fun j => smears_invariant z (r j) (ρ j) (C j) i)
      (hq.mono fun j hj => hj.1) (hq.mono fun j hj => hj.2) hT₀
    have hav : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
        |ratio ν a b r h (heads z r c l s * Q) j - L| ≤ δ := by
      filter_upwards [hu, hyper_le hplace, hyper_le hT] with j h₁ h₂ h₃
      let V := Fintype.piFinset fun _ : Fin m => box (ρ j)
      have hV : V.Nonempty := ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun _ =>
        WallGate.origin_mem _⟩
      have hr₁ : ratio ν a b r h (heads z r c l s * Q) j =
          (V.card : ℝ)⁻¹ * ∑ v ∈ V, F j fun k => C j k + v k := by
        have hh := ratio_sum ν a b r h V (fun _ => (V.card : ℝ)⁻¹)
          (Z := fun v j => heads z r c l s j * pairs z (r j) i fun k => C j k + v k) (j := j)
          fun v _ => (IsBoundedObservable.of_continuous h₃.continuous).mul
            (pairs_bounded z (r j) i _)
        rw [← Finset.mul_sum] at hh
        refine Eq.trans ?_ hh
        unfold ratio
        simp only [Pi.mul_apply, Q, smears_average]
        rw [← Finset.smul_sum, ← Finset.mul_sum, ← mul_smul_comm]
        rfl
      rw [hr₁]
      refine average_near hV fun v hv => (h₁ _ ?_).le
      refine (dist_pi_le_iff hε₁.le).mpr fun k => ?_
      exact ((h₂ k).2 (v k) (Fintype.mem_piFinset.mp hv k)).trans (min_le_left _ _)
    have hl := le_of_tendsto (hz.sub_const L).abs hav
    rwa [zero_sub, abs_neg] at hl
  exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ => by
    rw [zero_add]; exact hsmall δ hδ) (abs_nonneg L))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
