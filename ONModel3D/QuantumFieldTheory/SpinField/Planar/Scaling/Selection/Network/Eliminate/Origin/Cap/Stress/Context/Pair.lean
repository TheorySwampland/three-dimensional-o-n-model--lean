module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Common prices in the unit frame of one mark near the base point and of a
stress entry in the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

theorem moved_place {Y : Table} {v : Point 2} {r A : ℝ} (hY : Y ∈ Clean (Ball 0 r))
    (h : Table.Moved hν F p Q Δ Y 0 r A) :
    place v Y ∈ Clean (Ball v r) ∧ Table.Moved hν F p Q Δ (place v Y) v r A := by
  have hz : Table.zoom Δ v 1 Y = place v Y := by
    refine push_congr hY (fun x _ => ?_) fun x _ => Real.one_rpow _
    rw [one_smul,add_comm]
  have h₁ := h.zoom (v := v) one_pos hY
  rw [hz,smul_zero,add_zero,one_mul] at h₁
  refine ⟨clean_mono ?_ (clean_place v hY),h₁⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : radius (x - 0) < r := hx
  rw [sub_zero] at hx'
  change radius (x + v - v) < r
  rwa [add_sub_cancel_right]

theorem place_ball {Y : Table} {v : Point 2} {r : ℝ} (hY : Y ∈ Clean (ball 0 r)) : place v Y ∈ Clean (ball v r) := by
  refine clean_mono ?_ (clean_place v hY)
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
  exact mem_ball_zero_iff.mp hx

/-- Tables of the unit frame which stay tame after a dilation by two. -/
structure Calm (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) (Δ A : ℝ)
    (Z : Table) : Prop extends Tame hν F p Q Δ A Z where
  inner : Z ∈ Clean (Inner 0 (unit/32))
  half : Table.Moved hν F p Q Δ Z 0 (unit/2) A

private theorem frame_radius {x : Point 2} (hx : dist x base ≤ unit/512) : radius (x - 0) ≤ unit/32 := by
  have hs := small_pos
  exact (near_base (hx.trans (by linarith only [hs]))).2.le

/-- One mark near the base point. -/
theorem single_calm (S : Scene hν s T W κ M δ m X U K Λ) : ∃ A e₀ : ℝ, 0 ≤ A ∧ 0 < e₀ ∧
    ∀ e, 0 < e → e ≤ e₀ → ∀ (μ : Mark) (v : Point 2), dist v base ≤ reach →
      Calm hν F p Q Δ A (place v (seed Δ W e μ)) := by
  have hu := unit_pos
  have hs := small_pos
  have hs' : small ≤ unit/2^21 := le_rfl
  obtain ⟨A,e₀,hA,he₀,hseed⟩ := seed_moved S hs
  obtain ⟨C₁,hC₁,h₁⟩ := branch hν
  obtain ⟨C₂,hC₂,h₂⟩ := Mobius.Table.product hν
  refine ⟨C₁*A + C₂*A,e₀,by positivity,he₀,fun e he he' μ v hv => ?_⟩
  obtain ⟨hB,hb,hm,hp⟩ := hseed e he he' μ
  have hv' := reach_near hv
  have hplace := moved_place (v := v) hB hm
  have hmoved (r : ℝ) (hr : unit/2 ≤ r) : Table.Moved hν F p Q Δ (place v (seed Δ W e μ)) 0 r (C₁*A) := by
    have h := h₁ (Δ := Δ) S.cluster (n := 1) (fun _ => v) (fun _ => small) (fun _ => A) (fun _ => place v (seed Δ W e μ))
      (c := 0) (r := r) (by linarith only [hr,hu]) (fun _ => hs) (fun _ => hplace.1)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => (frame_radius hv').trans (by linarith only [hr,hu]))
      (fun _ => by linarith only [hs',hr,hu]) (fun _ => hplace.2)
    simpa using h
  have hinner : place v (seed Δ W e μ) ∈ Clean (Inner 0 (unit/32)) := by
    refine clean_mono (fun x hx => near_base ?_) (place_ball hb)
    have h₃ := dist_triangle x v base
    rw [mem_ball] at hx
    linarith only [h₃,hx,hv',hs]
  have hpr : Priced hν F p Q (place v (seed Δ W e μ)) 1 (C₂*A) := by
    have h := h₂ S.cluster (n := 1) (fun _ => v) (fun _ => small) (fun _ => A) (fun _ => seed Δ W e μ) (R := 1)
      one_pos (fun _ => hs) (fun _ => hb) (fun a b hab => absurd (Subsingleton.elim a b) hab) (fun _ => by
        have h₃ : ‖v‖ ≤ dist v base + ‖base‖ := by
          rw [dist_eq_norm]
          calc
            ‖v‖ = ‖(v - base) + base‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        rw [base_norm] at h₃
        have hu₁ : unit ≤ 1 := by unfold unit; norm_num
        linarith only [h₃,hv',hs',hu,hu₁]) (fun _ => hp)
    simpa using h
  exact ⟨⟨clean_mono (inner_mono (by linarith only [hu])) hinner,
    (hmoved unit (by linarith only [hu])).mono (le_add_of_nonneg_right (by positivity)),
    hpr.mono (le_add_of_nonneg_left (by positivity))⟩,hinner,
    (hmoved (unit/2) le_rfl).mono (le_add_of_nonneg_right (by positivity))⟩

/-- A mark near the base point and another one in the shell. -/
theorem pair_calm (S : Scene hν s T W κ M δ m X U K Λ) : ∃ A e₀ : ℝ, 0 ≤ A ∧ 0 < e₀ ∧
    ∀ e e', 0 < e → e ≤ e₀ → 0 < e' → e' ≤ e₀ → ∀ (μ μ' : Mark) (y v : Point 2), y ∈ shell → dist v base ≤ reach →
      Calm hν F p Q Δ A (place y (seed Δ W e μ) * place v (seed Δ W e' μ')) := by
  have hu := unit_pos
  have hs := small_pos
  have hs' : small ≤ unit/2^21 := le_rfl
  obtain ⟨A,e₀,hA,he₀,hseed⟩ := seed_moved S hs
  obtain ⟨C₁,hC₁,h₁⟩ := branch hν
  obtain ⟨C₂,hC₂,h₂⟩ := Mobius.Table.product hν
  refine ⟨C₁^2*A^2 + C₂^2*A^2,e₀,by positivity,he₀,fun e e' he hee he' hee' μ μ' y v hy hv => ?_⟩
  obtain ⟨hB,hb,hm,hp⟩ := hseed e he hee μ
  obtain ⟨hB',hb',hm',hp'⟩ := hseed e' he' hee' μ'
  have hy' : dist y base ≤ unit/512 := mem_closedBall.mp hy.1
  have hv' := reach_near hv
  have hap := shell_apart hy hv
  have hplace := moved_place (v := y) hB hm
  have hplace' := moved_place (v := v) hB' hm'
  have hdist : 1000*small < radius (y - v) := by
    rw [dist_eq_norm] at hap
    exact hap.trans_le (Current.Multiple.norm_le_radius _)
  have hsym : radius (v - y) = radius (y - v) := by
    rw [← neg_sub,Planar.Stress.Geometry.radius_neg]
  have hmoved (r : ℝ) (hr : unit/2 ≤ r) :
      Table.Moved hν F p Q Δ (place y (seed Δ W e μ) * place v (seed Δ W e' μ')) 0 r (C₁^2*A^2) := by
    have h := h₁ (Δ := Δ) S.cluster (n := 2) ![y,v] (fun _ => small) (fun _ => A)
      ![place y (seed Δ W e μ),place v (seed Δ W e' μ')] (c := 0) (r := r) (by linarith only [hr,hu]) (fun _ => hs)
      (fun i => by fin_cases i; exacts [hplace.1,hplace'.1]) (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change 200*(small+small) < radius (y - v)
          linarith only [hdist,hs]
        · change 200*(small+small) < radius (v - y)
          rw [hsym]
          linarith only [hdist,hs]
        · exact (hij rfl).elim) (fun i => by
        fin_cases i
        · exact (frame_radius hy').trans (by linarith only [hr,hu])
        · exact (frame_radius hv').trans (by linarith only [hr,hu])) (fun _ => by linarith only [hs',hr,hu])
      (fun i => by fin_cases i; exacts [hplace.2,hplace'.2])
    simpa [Fin.prod_univ_two] using h
  have hin {x z : Point 2} (hx : x ∈ ball z small) (hz : dist z base ≤ unit/512) : x ∈ Inner (0 : Point 2) (unit/32) := by
    refine near_base ?_
    have h₃ := dist_triangle x z base
    rw [mem_ball] at hx
    linarith only [h₃,hx,hz,hs]
  have hinner : place y (seed Δ W e μ) * place v (seed Δ W e' μ') ∈ Clean (Inner 0 (unit/32)) := by
    refine clean_mono ?_ (clean_mul (place_ball hb) (place_ball hb')
      (ball_disjoint_ball (by linarith only [hap,hs])))
    exact Set.union_subset (fun x hx => hin hx hy') fun x hx => hin hx hv'
  have hnorm {x : Point 2} (hx : dist x base ≤ unit/512) : ‖x‖ + 4*small < 1 := by
    have h₃ : ‖x‖ ≤ dist x base + ‖base‖ := by
      rw [dist_eq_norm]
      calc
        ‖x‖ = ‖(x - base) + base‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [base_norm] at h₃
    have hu₁ : unit ≤ 1 := by unfold unit; norm_num
    linarith only [h₃,hx,hs',hu,hu₁]
  have hpr : Priced hν F p Q (place y (seed Δ W e μ) * place v (seed Δ W e' μ')) 1 (C₂^2*A^2) := by
    have h := h₂ S.cluster (n := 2) ![y,v] (fun _ => small) (fun _ => A) ![seed Δ W e μ,seed Δ W e' μ'] (R := 1)
      one_pos (fun _ => hs) (fun i => by fin_cases i; exacts [hb,hb']) (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change 10*(small+small) < dist y v
          linarith only [hap,hs]
        · change 10*(small+small) < dist v y
          rw [dist_comm]
          linarith only [hap,hs]
        · exact (hij rfl).elim) (fun i => by fin_cases i; exacts [hnorm hy',hnorm hv'])
      (fun i => by fin_cases i; exacts [hp,hp'])
    simpa [Fin.prod_univ_two] using h
  exact ⟨⟨clean_mono (inner_mono (by linarith only [hu])) hinner,
    (hmoved unit (by linarith only [hu])).mono (le_add_of_nonneg_right (by positivity)),
    hpr.mono (le_add_of_nonneg_left (by positivity))⟩,hinner,
    (hmoved (unit/2) le_rfl).mono (le_add_of_nonneg_right (by positivity))⟩

/-- The state of a calm table is an image of a bounded vector. -/
theorem calm_source (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → (s : System Q Δ) → ∀ {Z : Table} {A : ℝ}, 0 ≤ A → Calm hν F p Q Δ A Z →
        ‖Table.state (normalizedKernel Q) Δ (stretch Δ 2 Z)‖ ≤ C*A ∧ stretch Δ 2 Z ∈ Clean (Inner 0 unit) ∧
          Planar.Stress.Insertion.Radial.flow (magneticExtension (normalizedKernel Q)) Δ (1/2)
            (Table.state (normalizedKernel Q) Δ (stretch Δ 2 Z)) = Table.state (normalizedKernel Q) Δ Z := by
  have hu := unit_pos
  obtain ⟨C,hC,hc⟩ := state_price hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ s Z A hA hZ
  have hin : stretch Δ 2 Z ∈ Clean (Inner 0 unit) :=
    clean_mono (inner_mono (by linarith only [hu])) (clean_stretch two_pos hZ.inner)
  have hm := hZ.half.zoom (v := 0) (two_pos : (0:ℝ) < 2) (clean_mono (inner_wide (by linarith only [hu])) hZ.inner)
  rw [zoom_zero,smul_zero,add_zero,mul_div_cancel₀ unit two_ne_zero] at hm
  refine ⟨hc hS hp hQ s hA hin hm,hin,?_⟩
  rw [← state_stretch s.geometry.conformal s.geometry.bounded ⟨by norm_num,by norm_num⟩
    (clean_mono (inner_mono (by unfold unit; norm_num)) hin)]
  congr 1
  have h := stretch_back (Δ := Δ) (Z := Z) (l := 1/2) (by norm_num) hZ.clean
  rwa [one_div,inv_inv,← one_div] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
