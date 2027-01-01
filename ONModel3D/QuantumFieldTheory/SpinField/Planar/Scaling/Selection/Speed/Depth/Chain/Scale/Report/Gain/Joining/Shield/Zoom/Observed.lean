module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair a family of separated priced tables with a single exterior cylinder on the same microscopic mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Equator.Rigid (axialUnit)
open Collision (cell)
open Network.Mobius (Table)
open Network.Mobius.Table (Mesh place read_shift sample_bounded tracks_cell Priced Clean position_sub)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

theorem observed_mesh :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}
      (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsRawField S → Q ∈ clusterLaws ν S p →
      ∀ {n : ℕ} (v : Fin n → Point 2) (ρ M : Fin n → ℝ) (T : Fin n → Table),
        (∀ i, 0 < ρ i) → (∀ i, T i ∈ Clean (ball 0 (ρ i))) →
        (∀ i j, i ≠ j → 10*(ρ i + ρ j) < dist (v i) (v j)) →
        (∀ i, Priced hν S p Q (T i) (ρ i) (M i)) →
        ∀ {R : ℝ} (m : Mesh ν S p Q R) (z : Spacing → Spacing)
          {O : Set (Point 2)} {Y : Field 2 → ℝ}, Cylinder O Y → (∀ ω, |Y ω| ≤ 1) →
          (∀ i x, x ∈ O → 2*ρ i ≤ dist x (v i)) → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ k in atTop, |∫ σ, m.read hν (∏ i, place (v i) (T i)) k σ *
            Y ((z (m.spacing k)).val • S (m.spacing k) σ) ∂ν.toMeasure| ≤
            C^n * (∏ i, M i) + ε := by
  obtain ⟨C,hC,hc⟩ := observed_product
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC',?_⟩
  intro ν hν F p Q hS hQ n v ρ M T hρ hT hv h R m z O Y hY hy ho ε hε
  let μ (i : Fin n) : Mesh ν F p Q (ρ i) := m.shift (v i) (ρ i) (hρ i).le
  let c (k : ℕ) (i : Fin n) : Site := cell (m.spacing k) (v i)
  have hM (i) : 0 ≤ M i := (h i).nonneg hQ (hρ i).le
  have hread (k : ℕ) : m.read hν (∏ i, place (v i) (T i)) k =
      Stress.Fixed.Construction.boxWord (c k) fun i => (μ i).read hν (T i) k := by
    funext σ
    have hp : m.read hν (∏ i, place (v i) (T i)) k σ =
        ∏ i, m.read hν (place (v i) (T i)) k σ := map_prod (MvPolynomial.eval _) _ _
    rw [hp]
    exact Finset.prod_congr rfl fun i _ =>
      congrFun (read_shift hν m (v i) (hρ i).le (T i) k) σ
  have hcont : Tendsto (fun δ : ℝ => C^n * ∏ i, (M i + δ)) (𝓝[>] 0) (𝓝 (C^n * ∏ i, M i)) := by
    have hd : Continuous fun δ : ℝ => C^n * ∏ i, (M i + δ) := by fun_prop
    have := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  obtain ⟨δ,hδ,hδ'⟩ := ((hcont.eventually_le_const
    (show C^n * ∏ i, M i < C^n * (∏ i, M i) + ε by linarith only [hε])).and self_mem_nhdsWithin).exists
  have hcenter (i) : Tendsto (fun k => position (m.spacing k) (c k i)) atTop (𝓝 (v i)) :=
    tracks_cell m.vanishing _ _ (Set.mem_univ (v i))
  have hnorm (b : Spacing) (x : Site) : ‖position b x‖ = b.val * ‖x‖ :=
    norm_sample_site b x
  have hsep : ∀ᶠ k in atTop, Stress.Fixed.Gap.Compact.ApartAt (c k) fun i => (μ i).radius k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hne => (hne hij).elim
    have h₁ := (((μ i).scale.add (μ j).scale).const_mul 10).eventually_lt
      ((hcenter i).sub (hcenter j)).norm ((dist_eq_norm (v i) (v j)) ▸ hv i j hij)
    filter_upwards [h₁] with k hk _
    rw [← position_sub,hnorm] at hk
    rw [dist_eq_norm]
    have hk' : (m.spacing k).val * (10 * ((μ i).radius k + (μ j).radius k)) <
        (m.spacing k).val * ‖c k i - c k j‖ := by
      refine lt_of_eq_of_lt ?_ hk
      change _ = 10 * ((m.spacing k).val * _ + (m.spacing k).val * _)
      ring
    exact (mul_lt_mul_iff_right₀ (m.spacing k).property).mp hk'

  filter_upwards [eventually_all.mpr fun i => h i (μ i) δ hδ',
    eventually_all.mpr fun i => (μ i).inside (hν := hν) (hT i),
    eventually_all.mpr fun i => (μ i).positive (hρ i),hsep,
    eventually_all.mpr fun i => misses m (hρ i) (ho i)] with k hk hin hr hs hout
  rw [hread]
  have hb := hc hν Finset.univ (c k) (fun i => (μ i).radius k) (fun i _ => hr i)
    (fun _ _ _ _ hne => hs.disjoint hne) (fun i => (μ i).read hν (T i) k)
    (fun _ _ => sample_bounded _ _ _) (fun i _ => hin i)
    (fun σ => Y ((z (m.spacing k)).val • F (m.spacing k) σ))
    (hY.continuous.measurable.comp (lattice_scaled hS z (m.spacing k)).1)
    (fun _ => hy _) _ (Recovery.Strong.Magnetic.local_lattice hS z _ hY.measurable)
    (fun i _ => hout i)
  rw [Finset.card_univ,Fintype.card_fin] at hb
  refine hb.trans (le_trans ?_ hδ)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _) fun i _ => hk i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
