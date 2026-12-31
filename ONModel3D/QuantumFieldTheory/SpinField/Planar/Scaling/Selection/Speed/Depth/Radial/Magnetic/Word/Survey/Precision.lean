module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Level

/-! Superexponential variation of each one-leg defect is sufficient
on any separated stencil. The bound makes no assumption about the
largest conditional prediction on rare records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open scoped Classical Topology


open Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Seed (Stencil)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

open UniqueCFT.Rigidity.Arc (complexSeries)
open WordJet (Direction testNorm)
open Profile (Realizes)
local notation "R" => MvPowerSeries (Fin r) ℝ

def Precise (v : Model Q Δ m (A × Tag.Bits)) (g k : ℕ) (D : Stencil q)
    (ρ : R →+* Direction) (p : Letter.Pattern (A × Tag.Bits) → R) (M : ℕ) :=
  ∀ B ≥ (1:ℝ), ∀ᶠ j in atTop, ∀ u : Finset (Index (D.order m j)), ∀ i ∉ u,
    variation v.K (shell m g (thickness k j)) (Seed.mark v) (D.order m j) ρ p M u i ≤
      (B⁻¹)^j

theorem accurate {g k M : ℕ} {D : Stencil q} {ρ : R →+* Direction}
    {φ : Terminal.Arc (Fin r)} (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)
    (hg : 0 < g) (hi : Function.Injective D.x) (hp : Precise v g k D ρ (Seed.source a) M) :
    Accurate v g k D ρ (Seed.source a) M := by
  intro B hB
  have hb : 1 < (width m:ℝ) := lt_trans one_lt_two v.wide
  obtain ⟨L,hL⟩ := window v.interior hb hg k D hi
  let w := D.order m
  let Y := fun j => shell m g (thickness k j)
  let N := fun j => L * width m ^ j
  let I := Σ j : {j // sites v.K (Y j) (w j) ⊆ box (N j)},
    Finset (Index (w j.val)) × Index (w j.val)
  let J := fun i : I => i.1.val
  let R₀ := max 1 |(entry v.system v.W 0 0)⁻¹|
  have hf (c) (x) : |Seed.mark v c x| ≤ R₀ := by
    rw [Seed.mark,abs_mul,Tag.abs_mark,mul_one]
    exact le_max_right ..
  obtain ⟨C,hC,d,h⟩ := envelope (Y := fun i => Y (J i)) (w := fun i => w (J i))
    (N := fun i => N (J i)) (q := q) hr ha hk (fun i => i.1.property)
    (fun _ => List.length_ofFn) (le_max_left ..) hf (fun i => i.2.1) (fun i => i.2.2)
  obtain ⟨A,hA,ht⟩ := level hC hB (b := width m) (by exact_mod_cast hb.le) L d
  filter_upwards [hL,ht,hp A hA] with j hj ht' ha'
  obtain ⟨t,ht₀,ht₁⟩ := ht'
  intro u i hi
  refine (h ⟨⟨j,hj⟩,u,i⟩ t ht₀).trans (le_trans ?_ ht₁)
  exact add_le_add (mul_le_mul_of_nonneg_left (ha' u i hi) ht₀.le) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
