module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Eigen

/-! Composing two half contractions gives local translation invariance of every radial reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}

variable {n : ℕ} {X Y P : Config 2 n} {w : Point 2}

theorem state_limit (hx : m.Represents r l W x) (hX : Good X)
    (c : Fin n → Fin 2) {v : ℕ → Fin n → Site}
    (hv : Tendsto (fun i => m.atSite i ∘ v i) atTop (𝓝 X)) :
    Tendsto (fun i => l i (Heat.Component.test (m.unit r i) c (v i))) W
      (𝓝 ⟪x,state (magneticExtension r.K) Δ c X⟫_ℝ) := by
  have ht := hx (hX.word c) v hv
  rw [vector_eq_state] at ht
  exact ht

private theorem moved {z : ℕ → Site} (hz : Tendsto (fun i => m.atSite i (z i)) atTop (𝓝 w))
    (hx : m.Represents r l W x)
    (hy : m.Represents r (fun i => shiftedRead (l i) (z i)) W y)
    (hX : Good X) (hY : Good Y) (he : ∀ j, X j = w + Y j) (c : Fin n → Fin 2) :
    ⟪x,state (magneticExtension r.K) Δ c X⟫_ℝ =
      ⟪y,state (magneticExtension r.K) Δ c Y⟫_ℝ := by
  let v : ℕ → Fin n → Site := m.round (hY.word c)
  have hv : Tendsto (fun i => m.atSite i ∘ v i) atTop (𝓝 Y) := m.tracks_round _
  let u i j := z i + v i j
  have hu : Tendsto (fun i => m.atSite i ∘ u i) atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    rw [he j]
    exact (hz.add (tendsto_pi_nhds.mp hv j)).congr fun i => (m.atSite_add i _ _).symm
  exact tendsto_nhds_unique (m.state_limit r hx hX c hu) (m.state_limit r hy hY c hv)

theorem center (w : Point 2) (hw : ‖w‖ < 1) :
    ∃ z : ℕ → Site, Tendsto (fun i => m.atSite i (z i)) atTop (𝓝 w) ∧
      ∀ᶠ i in atTop, z i ∈ box (m.u i) := by
  let z i := Collision.cell (reciprocal _ (m.pos i)) w
  have ha : Vanishing (fun i => reciprocal (m.u i) (m.pos i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp m.late)
  have hz : Tendsto (fun i => m.atSite i (z i)) atTop (𝓝 w) :=
    tendsto_pi_nhds.mp (Equator.Magnetic.rounded_limit ha
      (tendsto_const_nhds (x := fun _ : Fin 1 => w))) 0
  refine ⟨z,hz,?_⟩
  filter_upwards [hz.norm.eventually_lt_const hw] with i hi
  have hp : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos _)
  rw [m.atSite_norm,inv_mul_lt_iff₀ hp,mul_one] at hi
  exact mem_box_norm.mpr hi.le

include hd

/-- A half contraction around the origin agrees with one about the moving center. -/
theorem translation (hl : Regularity m.u m.β l) (hW : (W : Filter ℕ) ≤ atTop)
    (hx : m.Represents r l W x) (hx' : Eigen (magneticExtension r.K) Δ (95/32) x)
    (hX : Good X) (hY : Good Y) (hP : Good P) (hw : ‖w‖ < 1)
    (hxy : ∀ j, X j = w + Y j) (hpx : ∀ j, P j = X j + w)
    (c : Fin n → Fin 2) :
    ⟪x,state (magneticExtension r.K) Δ c P⟫_ℝ =
      ⟪x,state (magneticExtension r.K) Δ c X⟫_ℝ := by
  obtain ⟨z,hz,hz'⟩ := m.center w hw
  have hz₁ : ∀ᶠ i in atTop, z i ∈ box (1*m.u i) := by simpa using hz'
  obtain ⟨y,hy',hy⟩ := m.eigen_reading r hd (hl.translate hz₁) hW
  let t : ℝ := 1/2
  have ht : UnitRadius t := ⟨by norm_num [t],by norm_num [t]⟩
  have he : ∀ j, (t • P) j = w + (t • Y) j := by
    intro j
    rw [Pi.smul_apply,Pi.smul_apply,hpx,hxy]
    unfold t
    module
  have h₁ := m.moved r hz hx hy hX hY hxy c
  have h₂ := m.moved r hz hx hy (hP.shrink ht.1 ht.2) (hY.shrink ht.1 ht.2) he c
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht.1 (95/32:ℝ)).ne'
  have h := hd.geometry
  rw [h₁,← real_inner_smul_left,← hx' t ht,flow_symm h.conformal h.bounded ht,
    flow_state h.conformal h.bounded ht c hP,real_inner_smul_right,h₂]
  conv_rhs =>
    rw [← real_inner_smul_left,← hy' t ht,flow_symm h.conformal h.bounded ht,
      flow_state h.conformal h.bounded ht c hY,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
