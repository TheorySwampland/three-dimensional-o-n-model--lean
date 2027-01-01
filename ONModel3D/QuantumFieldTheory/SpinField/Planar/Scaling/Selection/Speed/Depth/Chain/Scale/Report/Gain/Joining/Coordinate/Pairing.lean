module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Actual

/-! The fixed sector excludes vacuum and retains all the nonconstant
coordinates of centered invariant cylinders. Test its unit sphere
with the eigenbasis of the actual magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus.Symmetry (fixed fixedEigen mem_eigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Joining.Lifting (Frame)
open Joining.Lifting.Lattice (base)
open Carrier.Balance (FixedOn)
open Carrier.Spin.Signal (Observes)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n N a : ℕ} {v : Model Q Δ m A} {d C : ℝ} {G : Reference.Source}
    {E : Submodule ℝ (space Q Δ)} {V : Hilbert v.q}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem separates (he : Selection.Letter.Packet.Field.Low.Outer v) (h : Sector E 3) (hf : E ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal)
    (e : E ≃ₗ[ℝ] F) (z : F) (hz : ‖z‖ = 1) :
    ∃ d : ℝ, ∃ _ : d ≤ 3, ∃ w : space Q Δ, ∃ _ : w ∈ fixedEigen v.system v.orthogonal d,
      ∃ _ : Selection.Letter.Packet.Field.Low.Observation v d w, test e w z ≠ 0 := by
  obtain ⟨r,l,x,y,t,hx,_,hy,hs⟩ := Selection.Letter.Packet.Field.Low.basis v.system v.orthogonal
  by_contra hn
  have ht {d : ℝ} {w : space Q Δ} (hd : d ≤ 3)
      (hw : w ∈ fixedEigen v.system v.orthogonal d) :
      ⟪(e.symm z).val,w⟫ = 0 := by
    rw [← test_apply]
    exact not_ne_iff.mp fun hp => hn ⟨d,hd,w,hw,(he.observe hd hw).some,hp⟩
  have hu := hs (e.symm z).val (hf (e.symm z).property)
    (fun i => ht le_rfl (hx i)) (fun i => ht (hy i).2.1.le (hy i).2.2)
  have hm : e.symm z = 0 := Subtype.ext (inner_self_eq_zero.mp
    ((Selection.Letter.Packet.Field.Low.band Q Δ).inner_left_of_mem_orthogonal (h.low (e.symm z).property) hu))
  have hz' : z = 0 := e.symm.map_eq_zero_iff.mp hm
  rw [hz',norm_zero] at hz
  exact zero_ne_one hz

def agreement (he : Selection.Letter.Packet.Field.Low.Outer v) (h : Sector E 3) (hf : E ≤ Selection.Letter.Packet.Field.Annulus.Symmetry.fixed v.system v.orthogonal)
    (e : E ≃ₗ[ℝ] F) (hg : Reference.Generates G (normalizedLaw Q))
    {f : Frame (base v) F} (u : f.Coordinates a N C)
    (hr : ∀ n, u.read n = read (actual v) (physical v) hg h e n)
    (hi : ∀ n V, Spectrum.Admitted (base v) V → FixedOn (base v).strict n V →
      let := v.system.finite 3
      (Selection.Letter.Packet.Field.Low.band Q Δ).starProjection (column (actual v) (physical v) hg n V) ∈ E) :
    Joining.Lifting.Lattice.Match u where
  probe := fun {_} _ {w} _ _ => test e w
  readable := by
    intro d hd w hw o n V ha hn
    let := v.system.finite 3
    have ht := scalar h (physical v) e (radius_one n) (mem_eigen.mp hw.1) hd (hi n V ha hn)
    rw [hr,read_apply,ht]
    exact actual_observes hg o hn
  separates := separates he h hf e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
