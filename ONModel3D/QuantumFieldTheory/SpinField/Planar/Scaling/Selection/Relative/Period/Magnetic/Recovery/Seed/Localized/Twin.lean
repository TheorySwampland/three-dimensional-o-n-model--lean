module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Measure an unmarked unit pair translated clear of the central ball. Its charge is the only remaining factor in the empty central test. -/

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

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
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

variable {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}
    (b : Beam h S.probes U g) {p : ℕ}

open Axis.Mixed (unitPair unitPair_injective)
open Current.Multiple (norm_le_radius)
open QFTInfra.Foundation (radius)
open Short.Free (functional_word)
open Mark (word)

def twin : Cloud 2 := fun i => (fun _ => 3) + unitPair i

theorem twin_injective : Function.Injective twin :=
  fun _ _ he => unitPair_injective (add_left_cancel he)

theorem twin_clear (i : Fin 2) : 1 < radius (twin i) := by
  refine lt_of_lt_of_le ?_ ((norm_le_pi_norm (twin i) 0).trans (norm_le_radius _))
  fin_cases i <;> norm_num [twin,unitPair]

omit [Fintype κ] in
theorem twin_value :
    W.norm M ^ 2 * Smooth.kernel a M (label W.spectrum W.seed ∘ fun _ : Fin 2 => 0)
      (region twin) = 1 := by
  have ht : region twin = Smooth.translateReal (fun _ => 3) (region unitPair) := rfl
  rw [ht,Smooth.kernel_translateReal a M W.prepared.available _ _ (show region unitPair ∈
    Smooth.separated 2 from unitPair_injective),W.norm_pair M]

theorem active_empty : S.active (Initial.Place.blank F q) = 1 := by
  let z := Initial.Place.blank F q
  have hp : Plain z.val := fun i => Fin.elim0 i
  have hz : count z.val.2 = 0 := sum_eq_zero fun i _ => hp i
  have hw : word J z.val = 1 := prod_eq_one fun i _ => Fin.elim0 i
  change S.rate^count z.val.2 • S.book.state S.form S.dual F z.val = _
  rw [hz,pow_zero,one_smul,S.book.plain S.form S.dual h.fit z.property.1 hp,hw]

include he in
theorem empty_probe (hx : Spread F twin j) :
    pair (S.probes (exteriorWord twin (fun _ => 0) (orbitUnit F j)))
        (Power.pure 1 (Slot.point η (Initial.Place.blank F q))) =
      (((realForm n).val.comp ψ) (W.charge M (orbitUnit F j).val))^2 := by
  let O := exteriorWord twin (fun _ => 0) (orbitUnit F j)
  have hp : Function.Injective (locations O) := twin_injective
  have hu : Short.units (W.charge M) O = W.charge M (orbitUnit F j).val ^ 2 := by
    change (∏ _ : Fin 2, W.charge M (orbitUnit F j).val) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [pair_pure,mul_one]
  change testAt (S.probes O) _ = _
  rw [satellite_action S _ hx,active_empty,he,Mark.view,LinearMap.comp_apply,
    LinearMap.mul_apply',mul_one]
  change Mark.moment (W.read M ((realForm n).val.comp ψ)) O = _
  rw [Fields.read,functional_word,Short.Free.value,ite_eq_left hp,Short.moment,hu,
    ← map_pow,← map_mul,← map_pow]
  rw [mul_left_comm]
  have h₀ : W.norm M ^ O.1 * Smooth.kernel a M (Short.tags (label W.spectrum W.seed) O)
      (region (locations O)) = 1 := twin_value (M := M) W
  rw [h₀,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
