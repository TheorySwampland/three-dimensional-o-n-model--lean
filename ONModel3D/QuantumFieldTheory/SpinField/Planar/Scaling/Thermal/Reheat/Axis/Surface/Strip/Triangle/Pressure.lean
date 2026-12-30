module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Pressure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform pressure estimate on the two sewn thermal triangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle

open Filter StatisticalMechanics PhaseDiagram
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal
open Planar.Recovery.Plane.Pressure.Thermal.Seam
open Planar.Recovery.Plane.Pressure.Thermal.Triangle
open scoped Matrix.Norms.L2Operator Topology

open MeasureTheory
open scoped Classical

section

variable (β : Length.Band)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

def canonicalPartition (n : ℕ) (A : Finset E) : ℝ :=
  (Fintype.card (V → Angular.Bits n) : ℝ)⁻¹ *
    ∑ u : V → Angular.Bits n, Periodic.weight β G A (XY.points V (Angular.canonical n ∘ u))

theorem canonicalPartition_tendsto (A : Finset E) :
    Tendsto (fun n => canonicalPartition β G n A) atTop (𝓝 (Periodic.partition β G A)) := by
  let W (η : V → Spin 2) := Periodic.weight β G A (XY.points V η)
  have hc : Continuous W := (Periodic.continuous_weight β G A).comp (XY.points V).continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ht (η : V → Spin 2) :
      Tendsto (fun n => W (Angular.canonical n ∘ Angular.record n η)) atTop (𝓝 (W η)) :=
    (hc.tendsto η).comp (tendsto_pi_nhds.mpr fun x => Angular.canonical_tendsto (η x))
  have h := Angular.record_limit (T := V) (fun n u => W (Angular.canonical n ∘ u))
    (f := W) (C := M) (fun _ _ => hM _ (Set.mem_univ _)) (.of_forall ht)
  have he := (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding (Periodic.weight β G A)
  change (∫ η, W η ∂spinProduct 2 V) = Periodic.partition β G A at he
  rw [he] at h
  simpa only [canonicalPartition,smul_eq_mul,W] using h

theorem log_canonicalPartition_tendsto (A : Finset E) :
    Tendsto (fun n => Real.log (canonicalPartition β G n A)) atTop (𝓝 (Periodic.value β G A)) :=
  (Real.continuousAt_log (Periodic.partition_pos β G A).ne').tendsto.comp (canonicalPartition_tendsto β G A)

end

theorem spatial_compare :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 ≤ C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        ∀ G : Network (Point m L) (Edge m L),
        (∀ e ∉ vertical (shape m) L,
          G.start e = (ordinary m L).start e ∧ G.stop e = (ordinary m L).stop e) →
        (∀ (i j : Fin 2) (p : Piece m.val L.val), p.Vertical → 0 < p.r →
          16*p.r ≤ L.val → 16*p.r ≤ m.val →
          Network.SurgeryPiece G (ordinary m L) (vertical (shape m) L) (face (shape m) L i j p)) →
        |Periodic.value β G Finset.univ - Periodic.value β (ordinary m L) Finset.univ| ≤ K*L.val + ε*R.val := by
  classical
  obtain ⟨K,hK,hrestore⟩ := Periodic.surgery Current.bounded_twist
  refine ⟨4*(4096*K),by positivity,?_⟩
  intro C ε hC hε
  filter_upwards [vertical_cover_surgery hC hK (show 0 < ε/4 by positivity),
    eventually_scale_bounds] with R hcover hscale
  intro β m L hm hm' hL hL' G hoff hp
  obtain ⟨P,hP,hgood,hcard⟩ := hcover m.val L.val hm hL hm' hL'
  let J := (Fin 2 × Fin 2) × ↥P
  let F (x : J) := face (shape m) L x.1.1 x.1.2 x.2.val
  have hc : |Periodic.value β G Finset.univ - Periodic.value β (ordinary m L) Finset.univ| ≤ (Fintype.card J : ℝ)*K := by
    refine hrestore β G (ordinary m L) (vertical (shape m) L) F hoff
      (fun x => face_subset_vertical (shape m) L x.1.1 x.1.2 x.2.val) ?_ ?_
    · intro e he
      obtain ⟨j,hj,hend⟩ := mem_vertical.mp he
      have hx : (e.1.2.coord (other j)).toNat < m.val := by
        have h := (e.1.2.valid (other j)).2
        change e.1.2.coord (other j) < (m.val : ℤ) at h
        exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg (e.1.2.valid (other j)).1]; exact h)
      obtain ⟨p,hp',hxy⟩ := hP _ hx _ (ZMod.val_lt _)
      exact ⟨⟨(e.1.2.tile,j),⟨p,hp'⟩⟩,mem_face.mpr ⟨hj,rfl,hend,hxy⟩⟩
    · intro x
      by_cases hr : x.2.val.r = 0
      · exact Or.inl (face_card_zero hr)
      obtain ⟨hrad,hvalid⟩ := hgood x.2.val x.2.property
      have hR : 16*x.2.val.r ≤ R.val := (Nat.mul_le_mul_left _ hrad).trans hscale.1
      exact hp x.1.1 x.1.2 x.2.val hvalid (Nat.pos_of_ne_zero hr) (hR.trans hL) (hR.trans hm)
  have hJ : (Fintype.card J : ℝ) = 4*(P.card : ℝ) := by
    simp [J,Fintype.card_prod,Nat.cast_mul]
  refine hc.trans ?_
  rw [hJ,mul_assoc]
  calc
    _ ≤ 4*(4096*K*L.val + ε/4*R.val) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

theorem pressure_bound :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        (∀ (i j : Fin 2) (p : Piece m.val L.val), p.Vertical → 0 < p.r →
          16*p.r ≤ L.val → 16*p.r ≤ m.val →
          Network.SurgeryPiece (graph m L) (ordinary m L) (vertical (shape m) L) (face (shape m) L i j p)) →
        |Periodic.value β (graph m L) Finset.univ - 2*m.val*m.val*L.val*Strip.Flat.pressure β| ≤ K*L.val + ε*R.val := by
  obtain ⟨K,hK,hS⟩ := spatial_compare
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [hS hC.le (half_pos hε),
    Periodic.flat_pressure_bound (I := Fin 2) (show 0 < ε/4 by positivity) hC] with R hS hF
  intro β m L hm hm' hL hL' hp
  have hs := hS β m L hm hm' hL hL' (graph m L) off_cut hp
  have hf := hF β (shape m) L hL hL' (fun _ _ => hm) (fun _ _ => hm')
  have hcell : (Fintype.card (Cell (shape m)) : ℝ) = 2*m.val*m.val := by
    rw [Planar.Recovery.Plane.Pressure.Thermal.Matrix.card_cells,Fin.sum_univ_two]
    simp only [shape,Nat.cast_add,Nat.cast_mul]
    ring
  rw [← Planar.Recovery.Plane.Pressure.Thermal.Matrix.period_eq_network,hcell,Fintype.card_fin] at hf
  change |Periodic.value β (ordinary m L) Finset.univ - 2*m.val*m.val*L.val*Strip.Flat.pressure β| ≤
    (2:ℝ)*(ε/4)*R.val at hf
  refine (abs_sub_le _ _ _).trans ((add_le_add hs hf).trans ?_)
  ring_nf
  exact le_rfl

theorem pressure :
    ∃ K ≥ (0 : ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (m L : ℕ+),
        R ≤ m → m.val ≤ C*R.val → R ≤ L → L.val ≤ C*R.val →
        ∀ᶠ n in atTop,
          |Real.log (canonicalPartition β (graph m L) n Finset.univ) -
            2*m.val*m.val*L.val*Strip.Flat.pressure β| ≤ K*L.val + ε*R.val := by
  obtain ⟨K,hK,h⟩ := pressure_bound
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR β m L hm hm' hL hL'
  have h₀ := hR β m L hm hm' hL hL' (face_piece m L)
  have hs : 0 < ε/2 * (R.val : ℝ) := mul_pos (half_pos hε) (Nat.cast_pos.mpr R.pos)
  have hc := log_canonicalPartition_tendsto β (graph m L) Finset.univ
  filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hs)] with n hn
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ _ _).trans ((add_le_add hn.le h₀).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle
end
