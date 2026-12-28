module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound

/-! # Two separated boxes bound the first flux prediction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


variable {r j : ℕ} {X Y : Observable} {x : Site}

theorem scalar_mul (hX : IsScalarProbe X) (hY : IsScalarProbe Y) :
    IsScalarProbe (X * Y) := by
  obtain ⟨r, hr⟩ := hX.supported
  obtain ⟨s, hs⟩ := hY.supported
  refine ⟨hX.bounded.mul hY.bounded, ⟨max r s, ?_⟩, ?_⟩
  · intro σ τ h
    exact congrArg₂ (· * ·) (dependsOn_box_mono (le_max_left _ _) hr h)
      (dependsOn_box_mono (le_max_right _ _) hs h)
  · intro O σ τ h
    exact congrArg₂ (· * ·) (hX.orthogonal O σ τ h) (hY.orthogonal O σ τ h)

theorem scalar (hi : (V i).Singlet) (hτ : ∀ c, (V (τ c)).Singlet)
    (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (j : ℕ) :
    IsScalarProbe (F V i τ A k t j) := by
  unfold F
  exact (IsScalarProbe.sum _ (fun a => .sum _ (fun b => .sum _
    (fun x => (scalar_mul (hi j) (Infinity.shift_scalar x (hτ (a,b) j))).smul _) _) _) _).smul _

theorem atom_bounded (V : ι → PointSource n) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (j : ℕ) (a b : Fin 3) (x : Site) : IsBoundedObservable (atom V i τ j a b x) :=
  ((V i).bounded j).mul (((V (τ (a,b))).bounded j).translate x)

theorem inner_le (ht : 0 < t) (N : ℕ) : inner t N ≤ ⌊t * N⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : t/128 ≤ t) (Nat.cast_nonneg N))

theorem support (ht : 0 < t) (hi : (V i).r j ≤ inner t (n j))
    (hτ : ∀ c, (V (τ c)).r j ≤ inner t (n j)) :
    DependsOn (F V i τ A k t j) (box (outer n t j) : Set Site) := by
  have hq := inner_le ht (n j)
  intro σ ρ h
  have he := dependsOn_box_mono (show (V i).r j ≤ outer n t j by unfold outer; omega)
    ((V i).support j) h
  simp only [F, Pi.smul_apply, Finset.sum_apply]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x hx => ?_)
  have hshift : shift x ((V (τ (a,b))).X j) σ = shift x ((V (τ (a,b))).X j) ρ := by
    apply (V (τ (a,b))).support j
    intro y hy
    have hn := hτ (a,b)
    exact h _ (Critical.Cut.box_subset (by unfold outer; omega)
      (Displacement.add_mem (Finset.mem_filter.mp hx).1 hy))
  simp only [atom, Pi.mul_apply, hshift, he]

open StatisticalMechanics (move)

theorem price_two {C : ℝ} (ht : 0 < t) {N : ℕ}
    (hx : x ∈ nodes t N) (hC : 0 < C) (hr : 2 ≤ inner t N)
    (hc : WallGate.Cost betaChi (box (4 * inner t N)) (box (inner t N))
      (cubeWall (4 * inner t N)) C) (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (sx : DependsOn X (box (inner t N) : Set Site))
    (sy : DependsOn Y (box (inner t N) : Set Site)) :
    prediction (X * shift x Y) (16 * ⌊t * N⌋₊) ≤
      C ^ 2 * (prediction X (inner t N) * prediction Y (inner t N)) := by
  let r := inner t N
  let R := 16 * ⌊t * N⌋₊
  obtain ⟨hx', hd⟩ := Finset.mem_filter.mp hx
  change 20 * (r : ℝ) < ‖x‖ at hd
  have hq := inner_le ht N
  have hsep : Compact.ApartAt ![0, x] (fun _ => r) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 10 * ((r : ℝ) + r) < dist (0 : Site) x
      rw [dist_zero_left]; linarith
    · change 10 * ((r : ℝ) + r) < dist x (0 : Site)
      rw [dist_zero_right]; linarith
    · exact (hij rfl).elim

  have hpos : 0 < R := by unfold R; omega
  have hmove (i : Fin 2) : move (![0, x] i) (box (4 * r)) ⊆ box (R - 1) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    have hw : ![0, x] i ∈ box (4 * ⌊t * N⌋₊) := by
      fin_cases i
      · exact Displacement.origin_mem _
      · exact hx'
    exact Critical.Cut.box_subset (by unfold R r; omega) (Displacement.add_mem hw hy)
  have hm := Infinity.product_price (X := ![X,Y]) hsep (fun _ => by unfold r; omega)
    hpos hmove hC (fun _ => hc) (by intro i; fin_cases i; exact hX; exact hY)
    (by intro i; fin_cases i; exact sx; exact sy)
  have he : boxWord ![0,x] ![X,Y] = X * shift x Y := by
    funext σ
    simp only [boxWord, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.mul_apply]
    exact congrArg (· * shift x Y σ) (congrFun (QFTInfra.LatticeMaximalCorrelation.shift_zero X) σ)
  rw [he, Fin.prod_univ_two] at hm
  exact hm

theorem price (ht : 0 < t) (hA : ContinuousOn A unitShell)
    (hc : ∀ u ∈ unitShell, location t (n j) u ∈ nodes t (n j))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a b x, x ∈ nodes t (n j) →
      prediction (atom V i τ j a b x) (outer n t j) ≤ M) :
    prediction (F V i τ A k t j) (outer n t j) ≤ t ^ (2 + k) * (mass A * M) := by
  let f (a b : Fin 3) (x : Site) : Observable :=
    weight A t (n j) a b x • atom V i τ j a b x
  let s := nodes t (n j)
  have h₀ (a b x) : IsBoundedObservable (f a b x) := (atom_bounded V i τ j a b x).smul _
  have h₁ (a b) : IsBoundedObservable (∑ x ∈ s, f a b x) := .finsetSum _ (h₀ a b) _
  have h₂ (a) : IsBoundedObservable (∑ b, ∑ x ∈ s, f a b x) := .finsetSum _ (h₁ a) _
  rw [F, prediction_smul, abs_of_pos (pow_pos ht _)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ht _).le
  refine (prediction_finsetSum_le _ _ h₂ Finset.univ).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (mass_le hA hc) hM))
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (prediction_finsetSum_le _ _ (h₁ a) Finset.univ).trans ?_
  refine Finset.sum_le_sum fun b _ => (prediction_finsetSum_le _ _ (h₀ a b) s).trans ?_
  refine Finset.sum_le_sum fun x hx => ?_
  unfold f
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left (hbound a b x hx) (abs_nonneg _)

theorem inner_degree {U : PointSource n} (hd : U.Degree p) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      prediction (U.X j) (inner t (n j)) ≤ D * t ^ (-p) := by
  obtain ⟨C, R, hC, hR, hp⟩ := hd.power
  refine ⟨C / (128 : ℝ) ^ (-p), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  filter_upwards [hp (t / 128) (by linarith [ht.1]) (by linarith [ht.1, ht.2])] with j hj
  refine hj.trans_eq ?_
  rw [Real.div_rpow ht.1.le (by norm_num : (0:ℝ) ≤ 128)]
  ring

theorem inner_tensor (hd : ∀ c, (V (τ c)).Degree 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, ∀ c,
      prediction ((V (τ c)).X j) (inner t (n j)) ≤ D * t ^ (-(3:ℝ)) := by
  choose B _ hb using fun c => inner_degree (hd c)
  obtain ⟨D,hD⟩ := Finite.exists_le B
  refine ⟨|D|+1, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr hb, self_mem_nhdsWithin] with t ht ht'
  filter_upwards [eventually_all.mpr ht] with j hj c
  exact (hj c).trans (mul_le_mul_of_nonneg_right
    ((hD c).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (Real.rpow_nonneg (show 0 < t from ht').le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
