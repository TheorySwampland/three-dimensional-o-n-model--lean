module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! The ordinary two-point limit fixes the square of the satellite amplitude with no sign choice at any order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (entry)
open Speed.Depth.Radial.Magnetic.Word.Seed (physical mark shifted above remainder)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open MeasureTheory

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {h : Room F q η γ} (S : Sheet hn ψ h o y)
    (he : S.form = W.read M ((realForm n).val.comp ψ))
    {k j l : ℕ} {x : Cloud k} (c : Fin k → Fin 2) {Y : ℕ → Cloud k}
local notation "J" => Jet ℂ n
local notation "E" => Mass F q

open Letter.Period.Magnetic.Short (origin region snap)
open Letter.Period.Magnetic.Short.Spin (label)
open Selection.Return.Local.Smooth (kernel sites)


variable {law : Letter.Pattern (A × Tag.Bits) → Jet ℂ n}
    {σ : Group3 →* Equiv.Perm A} (hs : v.U.letter = bits σ)
    (ht : 0 < entry v.system v.W 0 0)
    (hw : W.seed = physical v hs ht)
    (hl : ∀ t, ((realForm n).val.comp ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
    {U : Values n (A × Tag.Bits → Mass F q)}
    (hr : Reads hn ψ h (o := o) (y := y) U law)
    (b : Beam h S.probes U (mark v)) {p : ℕ}
    (e : Weights W S b p) (hp : 0 < p) (ha : Δ < α)

include he hw hl hr e hp ha

set_option maxHeartbeats 1200000 in
theorem amplitude_unit :
    (b.amplitude * ((realForm n).val.comp ψ) (W.norm M))^2 = 1 := by
  let K := Smooth.kernel a M (label W.spectrum W.seed ∘ fun _ : Fin 2 => 0) (region twin)
  let φ := ((realForm n).val.comp ψ)
  have he' : b.amplitude^2 = φ K := by
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun L => ?_)
    have h₀ : 0 < q := lt_of_lt_of_le (by norm_num) h.lower
    obtain ⟨j,hj⟩ := (spreads F twin_injective twin_clear).exists
    obtain ⟨l,hc⟩ := (fits F twin h₀).exists
    let t : Sight F q n := ⟨2,twin,fun _ => 0,j,l,⟨h₀,h.upper,hj,hc⟩,L⟩
    let z := Power.pure (1 : J) (Slot.point η (Initial.Place.blank F q))
    have ho : t.observer b z = L (b.amplitude^2) := by
      rw [t.observe]
      change L ((b.gain j)^2 * pair (S.probes
        (exteriorWord twin (fun _ => 0) (orbitUnit F j))) z) = _
      unfold z
      rw [empty_probe W S he hj,← mul_pow,e.gain]
    have hu := observer_limit W S he b hp t z
    rw [ho] at hu
    have hv := ordinary_limit hs ht W hw φ hl ha twin_injective (fun _ => 0) L
    rw [map_sub,sub_eq_zero]
    refine tendsto_nhds_unique hu (hv.congr' ?_)
    filter_upwards [exact_empty hn ψ h S.analytic S.invariant hr b t
      (Smooth.base_one v) hp e.radix] with d hd
    refine Eq.trans ?_ hd.symm
    rw [e.power]
    rfl
  rw [mul_pow,he',mul_comm,← map_pow,← map_mul]
  exact (congrArg φ (twin_value (M := M) W)).trans (map_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
