module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Limit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact set whose common neighborhood algebra is scalar admits small-information open neighborhoods. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Filter Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {K Y : Set ℂ} {ε : ℝ}

theorem exists_small_window (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hK : IsCompact K)
    (hY : IsOpen Y) (hwY : Window Y) (hd : Disjoint K (closure Y))
    (hinfo : ∀ {X Y : Set ℂ}, IsOpen X → Window X → IsOpen Y → Window Y →
      Disjoint (closure X) (closure Y) → FiniteInfo Ω (M X) (M Y))
    (hs : ∀ T : H →L[ℂ] H, (∀ W : Set ℂ, IsOpen W → K ⊆ W → T ∈ M W) →
      ∃ c : ℂ, T = c • (1 : H →L[ℂ] H))
    (hε : 0 < ε) :
    ∃ X : Set ℂ, IsOpen X ∧ Window X ∧ K ⊆ X ∧ Disjoint (closure X) (closure Y) ∧
      mutualInfo Ω (M X) (M Y) < ε := by
  obtain ⟨δ,hδ,hδY⟩ := hK.exists_cthickening_subset_open isClosed_closure.isOpen_compl
    (show K ⊆ (closure Y)ᶜ from fun _ hx => fun hy => Set.disjoint_left.mp hd hx hy)
  let r (n : ℕ) : ℝ := δ / (↑n+1)
  have hr (n : ℕ) : 0 < r n := div_pos hδ (by positivity)
  have hra : Antitone r := by
    intro i j hij
    exact div_le_div_of_nonneg_left hδ.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa only [r,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let A (n : ℕ) : Set ℂ := thickening (r n) K
  have hA : Antitone A := fun _ _ hij => thickening_mono (hra hij) _
  have hoA (n : ℕ) : IsOpen (A n) := isOpen_thickening
  have hKA (n : ℕ) : K ⊆ A n := self_subset_thickening (hr n) _
  have hclose (n : ℕ) : closure (A n) ⊆ cthickening δ K :=
    closure_minimal ((thickening_subset_cthickening _ _).trans
      (cthickening_mono (by simpa only [r,Nat.cast_zero,zero_add,div_one] using hra (Nat.zero_le n)) _))
      isClosed_cthickening
  have hwA (n : ℕ) : Window (A n) :=
    ⟨(hoA n).measurableSet,(hK.cthickening (r := δ)).isBounded.subset (subset_closure.trans (hclose n))⟩
  have hdA (n : ℕ) : Disjoint (closure (A n)) (closure Y) :=
    Set.disjoint_left.mpr fun _ hz hy => hδY (hclose n hz) hy
  have ha (n : ℕ) : Apart (M (A n)) (M Y) :=
    hm.locality ((hdA n).mono subset_closure subset_closure)
  have hs' (T : H →L[ℂ] H) (hT : ∀ n, T ∈ M (A n)) :
      ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
    apply hs T
    intro W hW hKW
    obtain ⟨e,he,hsub⟩ := hK.exists_cthickening_subset_open hW hKW
    obtain ⟨n,hn⟩ := (hrt.eventually_lt_const he).exists
    exact hm.isotone ((thickening_subset_cthickening _ _).trans
      ((cthickening_mono hn.le _).trans hsub)) (hT n)
  have hlim := mutual_tendsto_zero hΩ hm hY hwY hoA hwA hA
    ((hinfo (hoA 0) (hwA 0) hY hwY (hdA 0)).swap hΩ (ha 0))
    ((hdA 0).symm.mono subset_closure subset_closure) hs'
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨A n,hoA n,hwA n,hKA n,hdA n,by rwa [mutual_swap hΩ (ha n)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
