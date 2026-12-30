module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical

/-! Covariance on open planar sets. Two prescribed vectors are
enough to carry a reading through the bicommutant, after choosing
the same lifted finite matrices on both of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane)
open Position
open Ultra (operators)
open Light.Plane (InRect)
open Light.Wave (Layer On)
open Recovery.Plane.Cone.Physical (mem_pair)

open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

local notation "obs" => observe b hV ht
local notation "L[" y "]" => shift b hW ht y
local notation "M" => localNet b hV ht

theorem shift_cancel (y : ℂ) (x : H) : L[y] (L[-y] x) = x := by
  change (L[y] * L[-y]) x = x
  rw [← shift_add,add_neg_cancel,shift_zero]
  rfl

theorem observation (y : ℂ) (D : Set ℂ) (hd : IsOpen D) (P : Light.Patch)
    (X : operators Layer) (hP : InRect V∞ t ((·+y) ⁻¹' D) P) (hX : On V∞ P X) :
    L[y] * obs X * L[-y] ∈ localNet b hV ht D := by
  have hf := hP.framed
  obtain ⟨a,d,hab,hp⟩ := hP
  let B (i : ℕ) := Light.Edge.region t i a d
  have hb : InRect V∞ t ((·+y) ⁻¹' D) (fun i _ => B i) :=
    ⟨a,d,hab,.of_forall fun p z hz => (Light.Edge.mem_region t p.1 a d z).mp hz⟩
  have hr : ∀ᶠ i in U, Light.Plane.rowOn W X i (B i) :=
    Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a d) hp hX
  apply mem_pair
  intro x z
  obtain ⟨K,T,hT,he⟩ := select_pair b hW ht hr (J (L[-y] x)) (J (L[-y] z))
  obtain ⟨hq,Y,hY,hy⟩ := carry b hW ht y hd hb hT
  refine ⟨obs Y, observe_mem b hV ht hq hY, ?_, ?_⟩

  · have hx := compare b hW ht y hf hq.framed hX hY hy (L[-y] x)
      (fun s hs => (he s hs).1)
    rw [shift_cancel] at hx
    exact hx
  · have hz := compare b hW ht y hf hq.framed hX hY hy (L[-y] z)
      (fun s hs => (he s hs).2)
    rw [shift_cancel] at hz
    exact hz
private theorem plane_neg (y : ℂ) : -(plane y) = plane (-y) := by
  simp [UniqueCFT.Geometry.Pulse.plane]

theorem spatial_of_observations (T : Translation H)
    (hp : ∀ y : ℂ, T.op (plane y) = shift b hW ht y)
    (h : ∀ y D, IsOpen D → ∀ P X, InRect (nested U W) t ((·+y) ⁻¹' D) P →
      Light.Wave.On (nested U W) P X →
      shift b hW ht y * observe b (nested_le U hW) ht X * shift b hW ht (-y) ∈ M D) :
    Lower.Surface.Spatial T M := by
  have hle (y : ℂ) (D : Set ℂ) (hD : IsOpen D) :
      conjugate (UniqueCFT.Modular.Table.translation T (plane y)) (M ((·+y) ⁻¹' D)) ≤ M D := by
    apply conjugate_le.mpr
    apply (localNet_le b (nested_le U hW) ht).mpr
    intro P X hP hX
    apply mem_conjugate.mpr
    change T.op (plane y) * observe b (nested_le U hW) ht X * T.op (-(plane y)) ∈ M D
    rw [plane_neg,hp y,hp (-y)]
    exact h y D hD P X hP hX
  intro y D hD
  refine le_antisymm (hle y D hD) ?_
  let E : Set ℂ := (·+y) ⁻¹' D
  have hE : IsOpen E := hD.preimage (continuous_id.add continuous_const)
  have he : ((· + -y) ⁻¹' E) = D := by
    ext z
    change z + -y + y ∈ D ↔ z ∈ D
    rw [add_assoc,neg_add_cancel,add_zero]
  have hinv : (UniqueCFT.Modular.Table.translation T (plane (-y)))⁻¹ = UniqueCFT.Modular.Table.translation T (plane y) := by
    ext z
    change T.op (-(plane (-y))) z = T.op (plane y) z
    rw [← plane_neg y,neg_neg]
  have hrev := hle (-y) E hE
  rw [he] at hrev
  simpa only [hinv] using conjugate_le.mp hrev
theorem spatial : Lower.Surface.Spatial (translation b hW ht)
    (localNet b hV ht) :=
  spatial_of_observations b hW ht (translation b hW ht)
    (translation_plane b hW ht) (observation b hW ht)
theorem move_ball (a c : ℂ) {r : ℝ} (hr : 0 < r) {Y : H →L[ℂ] H}
    (hY : Y ∈ M (Metric.ball a (r/2))) :
    ∀ᶠ y in 𝓝 (c-a), L[y] * Y * L[-y] ∈ M (Metric.ball c r) := by
  filter_upwards [Metric.ball_mem_nhds (c-a) (half_pos hr)] with y hy
  have hsub : Metric.ball a (r/2) ⊆ (· + y) ⁻¹' Metric.ball c r := by
    intro z hz
    change dist (z+y) c < r
    have hc : dist (a+y) c = dist y (c-a) := calc
      _ = dist (a+y) (a+(c-a)) := by rw [add_comm a (c-a),sub_add_cancel]
      _ = _ := dist_add_left _ _ _
    calc
      _ ≤ dist (z+y) (a+y) + dist (a+y) c := dist_triangle _ _ _
      _ = dist z a + dist y (c-a) := by rw [dist_add_right,hc]
      _ < r/2 + r/2 := add_lt_add hz hy
      _ = r := add_halves r
  have hcov := spatial b hW ht y (Metric.ball c r) Metric.isOpen_ball
  have hmem := (conjugate_le.mp hcov.le) ((localNet_mono b (nested_le U hW) ht hsub) hY)
  have h := mem_conjugate.mp hmem
  change (Physical.translation b hW ht).op (plane y) * Y *
    (Physical.translation b hW ht).op (-(plane y)) ∈ M (Metric.ball c r) at h
  have hn : -(plane y) = plane (-y) := by simp [UniqueCFT.Geometry.Pulse.plane]
  rw [hn,translation_plane,translation_plane] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical
end
