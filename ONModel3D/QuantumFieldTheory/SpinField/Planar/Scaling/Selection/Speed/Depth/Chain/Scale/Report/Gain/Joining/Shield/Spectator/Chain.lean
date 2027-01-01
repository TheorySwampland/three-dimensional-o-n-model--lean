module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Clock

/-! Every wall on a fixed finite drawing is covered and charged on the original realizing sequence. The cost of each ordinary leg is fixed before the drawing is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open Critical NonGaussian Filter Network Stress.Fixed
open Network.Diagram (Shape Data Leg Branch Chain first)
open Cut.Lattice (wall atMark)
open Equator.Rigid (Measured axialUnit normalizedLaw normalizedKernel Growth)
open Network.Eliminate (low)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A : ℝ} {R : Spacing} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

open Network.Flow.Mark (Book)
variable {κ : Type} [Fintype κ] {b : Book κ} {d M C E : ℝ}
    [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)} {U : Set (FieldLaw 2)}

local notation "leftEnd" => Short.inner hν R b.unit b.base b.left
local notation "rightEnd" => Short.outer hν R b.unit b.base b.right
local notation "q₀" => ((B:ℝ)^(-E))

open scoped Ring

variable (h : Clock ν S p Q t)
include h

theorem Clock.walls (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hf : ∀ᶠ n in atTop, Tree.Fits R (t n) A B x)
    (hh : b.hi < R.val) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C E B i (leftEnd i) (rightEnd i))
    {L : ℝ} (ht : ∀ᶠ i in atTop, ‖(Eliminate.Wall.channel e ν (leftEnd i) (rightEnd i))⁻¹ʳ‖ ≤ 2 →
      Treated ν e (leftEnd i) (rightEnd i) L) :
    ∀ᶠ n in atTop, CoveredWalls b R B (t n) x ∧ Charged hν b e R B M C E (t n) x ∧
      ∀ i : Chain s, ∀ j ≤ s.2.2 i, let r := wall R (t n) B x i j
        Treated ν e (leftEnd r) (rightEnd r) L := by
  have hb := hf.exists.choose_spec.pos
  have each (i : Chain s) (j : ℕ) (hj : j < s.2.2 i+1) :
      ∀ᶠ n in atTop, let r := wall R (t n) B x i j
        Cut.Lattice.Covered R b.left r ∧ Height.Effective e ν M C E B r (leftEnd r) (rightEnd r) ∧
        Treated ν e (leftEnd r) (rightEnd r) L := by
    have hw' : Tendsto (fun n => wall R (t n) B x i j) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)) (h.entry hb R x (.inr i))
    filter_upwards [hw'.eventually (Cut.Lattice.covered R b.left hh),hw'.eventually hE,
      hw'.eventually ht,(h.at_wall hν hS hp hw hf i j hj).eventually_mem hU] with n hc he hu hn
    exact ⟨hc,he hn,hu (he hn).inverse⟩
  filter_upwards [eventually_all.mpr fun i =>
    (eventually_all_finset (Finset.range (s.2.2 i + 1))).mpr fun j hj =>
      each i j (Finset.mem_range.mp hj)] with n hn
  exact ⟨fun i j hj => (hn i j (Finset.mem_range.mpr hj)).1,
    fun i j hj => (hn i j (Finset.mem_range.mpr hj)).2.1,
    fun i j hj => (hn i j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).2.2⟩

theorem Clock.legs (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (R : Spacing) :
    ∃ K ≥ (1:ℝ), ∀ {s : Shape} (x : Data s), ∀ᶠ n in atTop, ∀ i : Leg s,
      prediction (Tree.leg hν R (t n) (x.1 i).2.1 (x.1 i).2.2).val
        (Wall.radius R (t n) (x.1 i).2.1.val) ≤ K := by
  obtain ⟨K,hK,U,hU,hleg⟩ := Tree.one_leg hν hS hp hQ R
  refine ⟨K,hK,fun x => eventually_all.mpr fun i => ?_⟩
  let r := (x.1 i).2.1
  have hl := Mobius.Table.dilate_law hν hS hp hw hQ h.small h.laws
    ⟨r.val⁻¹,inv_pos.mpr r.property⟩
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [h.small.eventually_le_const (Real.exp_pos (-c))] with n hn
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hn)
  filter_upwards [(tendsto_atTop_add_const_right _ (Real.log r.val) ht).eventually hleg,
    hl.eventually_mem hU] with n hn hu
  rw [Tree.leg_radius,Tree.leg_spacing] at hn
  exact hn hu (x.1 i).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
