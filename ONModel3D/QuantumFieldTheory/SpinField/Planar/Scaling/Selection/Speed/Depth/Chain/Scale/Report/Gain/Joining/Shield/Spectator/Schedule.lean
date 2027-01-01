module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Alphabet
import Mathlib.Tactic.Linarith

/-! Determine all endpoint charges before choosing a frame. The same microscopic clock then identifies every legal tuned family. -/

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

structure Schedule (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    [FiniteDimensional ℝ (low Q b.base d)]
    (e : OrthonormalBasis κ ℝ (low Q b.base d)) (R : Spacing)
    (A : ℝ) (B : ℕ) (M C E : ℝ) (t : ℕ → ℝ) where
  D : ℝ
  K : ℝ
  L : ℝ
  leg : 1 ≤ K
  entry : 1 ≤ D
  ready : ∀ {s : Shape} (x : Data s), Diagram.Valid A B x → ∀ᶠ n in atTop,
    (∃ h : Tree.Fits R (t n) A B x, Series hν e
      (Short.inner hν R b.unit b.base b.left) (Short.outer hν R b.unit b.base b.right) h
      K L D ((B:ℝ)^(-E))) ∧
    CoveredWalls b R B (t n) x ∧ Charged hν b e R B M C E (t n) x

theorem Clock.schedule (h : Clock ν S p Q t) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hA : 32 ≤ A) (hB : A^2 < (B:ℝ))
    (hr : R.val < 1/2) (hRA : 2 ≤ R.val * A) (hh : b.hi < R.val) (hu : b.unit.val ≤ 1)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C E B i (leftEnd i) (rightEnd i)) :
    Nonempty (Schedule hν b e R A B M C E t) := by
  have hR : R.val ≤ 1 := by linarith only [hr]
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,h.small,h.laws⟩
  obtain ⟨P,hP,hleg⟩ := h.legs hν hS hp hw hQ R
  obtain ⟨K,hK,hk⟩ := point_local hν R hR
  obtain ⟨L,_,ht⟩ := templates hν R hh hr hu b.base e b.left b.right
  obtain ⟨D,hD,hd⟩ := reading_bound hν e leftEnd rightEnd hP ((1+2*(2*C+1)*M)/q₀)
    (Real.rpow_nonneg (Nat.cast_nonneg B) (-E))
  refine ⟨⟨D,K,L,hK,hD,fun x hx => ?_⟩⟩
  have hf := h.fits hA hB hR hRA hx
  filter_upwards [hf,hleg x,h.walls hS hp hw hf hh hU hE ht] with n hn hl ha
  refine ⟨⟨hn,hk hn,ha.2.2,fun z => hd hn z hl ?_⟩,ha.1,ha.2.1⟩
  exact fun i Y => Wall.packet_price e leftEnd rightEnd hM hC hn.pos
    (le_refl q₀) Y _ (fun j hj => ha.2.1 i j (Nat.lt_succ_of_le hj))

open Network.Flow
variable {Φ : Frame κ} {m : Family → ℝ} {L : Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End ℝ (κ → ℝ)}

theorem Schedule.stage (a : Schedule hν b e R Φ.protect B M C E t)
    (h : Clock ν S p Q t) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Critical.Interaction.Scales Q b.base)
    (hL : Mark.Agrees L (normalizedKernel Q) b.base) (hQ : Mobius.Table.Symmetric (normalizedKernel Q))
    (he : Φ.ends = b.ends) (hd : ∀ y, Mark.gram Φ L (D y) = y) (hc : Mark.Similar L)
    (hΦ : Fit Φ) (hB : Φ.ratio.val = (B:ℝ)) (hm : b.Printed L D Φ m) :
    ∃ s : Stage hν e leftEnd rightEnd Φ R B m,
      s.clock = t ∧ s.D = a.D ∧ s.q = q₀ := by
  refine ⟨⟨hΦ,hB,t,a.K,a.L,a.D,q₀,a.leg,fun x hx => (a.ready x hx).mono fun _ hn => hn.1,
    ?_⟩,rfl,rfl,rfl⟩
  intro w hw ht
  have hh : Diagram.Valid Φ.protect B (Mark.Tree.data w) := by
    rw [← hB]
    exact valid_draw hΦ.one Φ.ratio_ge hΦ.ratio (P := kinds w) (fun _ => rfl) hw
  have ha := a.ready _ hh
  exact identification hS hp h.small h.laws hs hL hQ he hd hc hΦ hB hm hw ht
    (ha.mono fun _ hn => hn.1.choose) (ha.mono fun _ hn => hn.2.1) (ha.mono fun _ hn => hn.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
