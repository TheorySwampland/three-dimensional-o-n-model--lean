module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Bound

/-! # Uniform control of the mirror height from a movable shell -/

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


open Shell (mirror)
open Construction.Displacement (inBox_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {G : ℝ → ℕ → Observable} {g : ℝ → ℝ → ℝ} {p B D R t : ℝ}

/-- A single shell price paid at its first enclosing wall. -/
def Initial (n : ℕ → ℕ) (G : ℝ → ℕ → Observable) (p B : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
    IsScalarProbe (G t j) ∧ DependsOn (G t j) (box (outer n t j) : Set Site) ∧
    prediction (G t j) (outer n t j) ≤ B * ((mesh (n j)).val * outer n t j) ^ (-p)

/-- The mirror may move on any subsequence. -/
def ReadsMirror (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ → ℕ)
    (G : ℝ → ℕ → Observable) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t h : ℝ, 0 < t → 8*t < h → ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop →
    ∀ {s : ℕ → ℕ}, Tendsto (fun j => (mesh (n (β j))).val * s j) atTop (𝓝 h) →
      Tendsto (fun j => mirror ν (G t (β j)) (s j)) atTop (𝓝 (g t h))

theorem outer_limit (hn : Tendsto n atTop atTop) (ht : 0 < t) :
    Tendsto (fun j => (mesh (n j)).val * outer n t j) atTop (𝓝 (16*t)) := by
  refine ((PointSource.fraction_limit hn ht).const_mul 16).congr' (.of_forall fun j => ?_)
  simp only [outer, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]

/-- The height estimate uses only boundedness of the row. It applies to
a flux enclosing one magnetic spin as well as to a scalar probe. -/
theorem fixed_price_of_bounds (hν : IsFreeBoundaryState betaChi ν) (hw : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B)
    (hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      IsBoundedObservable (G t j) ∧ DependsOn (G t j) (box (outer n t j) : Set Site) ∧
      prediction (G t j) (outer n t j) ≤ B * ((mesh (n j)).val * outer n t j) ^ (-p)) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ g : ℝ → ℝ → ℝ, ReadsMirror ν (n ∘ φ) (fun t => G t ∘ φ) g →
      ∀ h : ℝ, 0 < h → h ≤ R → g (h/256) h ≤ D * h ^ (-p) := by
  obtain ⟨C, hC, hc⟩ := Shell.mirror_bound_of_twist hν hw
  obtain ⟨R, hR, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  refine ⟨C * B / (16 : ℝ)^(-p), R, by positivity, hR, ?_⟩
  intro φ hφ g hg h hh hh'
  have ht : 0 < h / 256 := by positivity
  have hj := PointSource.fraction_limit (hn.comp hφ) hh
  have hs := outer_limit (hn.comp hφ) ht
  have hm := hg (h/256) h ht (by linarith) (β := id) tendsto_id
    (s := fun j => ⌊h * (n ∘ φ) j⌋₊) hj
  have hd := ((hs.rpow_const (p := -p) (Or.inl (by positivity))).const_mul B).const_mul C
  have he : C * (B * (16 * (h / 256)) ^ (-p)) = C * B / (16 : ℝ)^(-p) * h ^ (-p) := by
    rw [show 16 * (h / 256) = h / 16 by ring, Real.div_rpow hh.le (by norm_num : (0:ℝ) ≤ 16)]
    ring
  rw [he] at hd
  refine le_of_tendsto_of_tendsto hm hd ?_
  filter_upwards [hφ.eventually (hsmall (show h/256 ∈ Set.Ioo 0 R from ⟨ht,by linarith⟩)),
    (large (hn.comp hφ) ht).eventually_gt_atTop 0, (hs.const_mul 8).eventually_lt hj (by linarith)]
    with j hrow hr hsep
  have hhx := inBox_bounded ν hrow.1 hrow.2.1
  have hl : 8 * outer (n ∘ φ) (h/256) j < ⌊h * (n ∘ φ) j⌋₊ := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (mul_lt_mul_iff_right₀ (mesh (n (φ j))).property).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
    exact hsep
  exact (hc _ hr _ hhx.measurable hhx.memLp hhx.dependsOn _ hl).trans
    (mul_le_mul_of_nonneg_left hrow.2.2 hC.le)

theorem fixed_price (hν : IsFreeBoundaryState betaChi ν) (hw : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hi : Initial n G p B) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ g : ℝ → ℝ → ℝ, ReadsMirror ν (n ∘ φ) (fun t => G t ∘ φ) g →
      ∀ h : ℝ, 0 < h → h ≤ R → g (h/256) h ≤ D * h ^ (-p) := by
  refine fixed_price_of_bounds hν hw hn hB ?_
  exact hi.mono fun _ ht => ht.mono fun _ hj => ⟨hj.1.bounded,hj.2⟩

theorem ReadsMirror.compact (hg : ReadsMirror ν n G g) (ht : 0 < t)
    (hb : ∀ h : ℝ, 0 < h → h ≤ R → g (h/256) h ≤ D * h ^ (-p))
    (he : ∀ t h : ℝ, 0 < t → 8*t < h → g t h = g (h/256) h) :
    ∀ᶠ j in atTop, ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc (16*t) R →
      mirror ν (G t j) k ≤ (D+1) * ((mesh (n j)).val * k) ^ (-p) := by
  by_contra! hf
  choose f k hf hk hu using fun l : ℕ => show ∃ j k : ℕ, l < j ∧
      (mesh (n j)).val * k ∈ Set.Icc (16*t) R ∧
      (D+1) * ((mesh (n j)).val * k)^(-p) < mirror ν (G t j) k from by
    obtain ⟨j, ⟨k,hk,hu⟩, hj⟩ := (hf.and_eventually (eventually_gt_atTop l)).exists
    exact ⟨j, k, hj, hk, hu⟩
  have hβ : Tendsto f atTop atTop := tendsto_atTop_mono (fun l => (hf l).le) tendsto_id
  obtain ⟨h, hh, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq hk
  have hsep : 8*t < h := by linarith [hh.1]
  have hpos : 0 < h := by linarith
  have h₁ := hg t h ht hsep (hβ.comp hφ.tendsto_atTop) (s := k ∘ φ) hs
  have h₂ := (hs.rpow_const (p := -p) (Or.inl hpos.ne')).const_mul (D+1)
  have hlt : g t h < (D+1) * h ^ (-p) := by
    rw [he t h ht hsep]
    exact (hb h hpos hh.2).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) (Real.rpow_pos_of_pos hpos _))
  obtain ⟨j,hj⟩ := (h₁.eventually_lt h₂ hlt).exists
  exact hj.not_ge (hu (φ j)).le

/-- The passage to an interval of heights uses compactness after fixing the
shell radius. Neither the speed of convergence nor the mesh is chosen yet. -/
theorem approximation_from_limits (hν : IsFreeBoundaryState betaChi ν) (hw : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hi : Initial n G p B)
    (hj : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ g : ℝ → ℝ → ℝ, ReadsMirror ν (n ∘ φ ∘ ψ) (fun t => G t ∘ φ ∘ ψ) g ∧
        ∀ t h : ℝ, 0 < t → 8*t < h → g t h = g (h/256) h) :
    ∃ C R : ℝ, Approximation ν n p C R G (outer n) := by
  obtain ⟨D,R,_,hR,hb⟩ := fixed_price hν hw hn hB hi
  refine ⟨max B (D+1), R, hB.trans_le (le_max_left ..), hR, ?_, ?_, small n⟩
  · filter_upwards [hi,self_mem_nhdsWithin] with t hinit ht
    have ht' : 0 < t := ht
    have hL := ((outer_limit hn ht').const_mul 2).eventually_const_le
      (by linarith : 16*t < 2*(16*t))
    have hcomp : ∀ᶠ j in atTop, ∀ k : ℕ, (mesh (n j)).val * k ∈ Set.Icc (16*t) R →
        mirror ν (G t j) k ≤ (D+1) * ((mesh (n j)).val * k) ^ (-p) := by
      by_contra! hf
      obtain ⟨φ, hφ, bad⟩ := extraction_of_frequently_atTop hf
      obtain ⟨ψ, hψ, g, hg, he⟩ := hj φ hφ
      have hh := hg.compact ht' (hb (φ ∘ ψ) (hφ.comp hψ).tendsto_atTop g hg) he
      obtain ⟨j,hj'⟩ := hh.exists
      obtain ⟨k,hk,hbad⟩ := bad (ψ j)
      exact hbad.not_ge (hj' k hk)
    filter_upwards [hinit,hL,hcomp] with j hrow hr hm
    refine ⟨hrow.1,hrow.2.1,hrow.2.2.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.rpow_nonneg (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _)
    intro k hk hk'
    have hl := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk)
      (mesh (n j)).property.le
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at hl
    exact (hm k ⟨hr.trans hl,hk'⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (mul_nonneg (mesh _).property.le (Nat.cast_nonneg _)) _))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact large hn ht

theorem ReadsMirror.approximation (hg : ReadsMirror ν n G g)
    (hν : IsFreeBoundaryState betaChi ν) (hw : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hB : 0 < B) (hi : Initial n G p B)
    (he : ∀ t h : ℝ, 0 < t → 8*t < h → g t h = g (h/256) h) :
    ∃ C R : ℝ, Approximation ν n p C R G (outer n) := by
  apply approximation_from_limits hν hw hn hB hi
  intro φ hφ
  refine ⟨id, strictMono_id, g, ?_, he⟩
  intro t h ht hh β hβ s hs
  exact hg t h ht hh (hφ.tendsto_atTop.comp hβ) (s := s) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
