module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe

/-! Exact normalization of the two-leg weight gauge and each remote magnetic probe after applying a quotient reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open Network.Flow (Frame)
open Network.Flow.Mark (Carries mirror swap)
open Network.Flow.Slot.Room (far)
open Axis.Mixed (unitPair unitPair_injective)

def pairAt (d x y : Spacing) : Family :=
  ⟨2,fun i => if i = 0 then .inl (0,x,0) else .inl (Pi.single 0 d.val,y,0)⟩

theorem pair_locations (d x y : Spacing) : locations (pairAt d x y) = d.val • unitPair := by
  funext i
  fin_cases i
  · change (0 : Fin 3 → ℝ) = d.val • (0 : Fin 3 → ℝ)
    rw [smul_zero]
  change (Pi.single 0 d.val : Fin 3 → ℝ) = d.val • Pi.single 0 1
  funext j
  by_cases hj : j = 0
  · subst j
    rw [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul,mul_one]
  rw [Pi.smul_apply,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,smul_zero]

theorem pair_read (hs : u.Scales M φ) (d x y : Spacing) :
    φ (χ d.val)^2 * Network.Flow.Mark.moment H (pairAt d x y) = φ (χ x.val) * φ (χ y.val) := by
  have hx : Function.Injective (locations (pairAt d x y)) := by
    rw [pair_locations]
    exact fun _ _ he => unitPair_injective (smul_right_injective _ d.property.ne' he)
  have hu : units χ (pairAt d x y) = χ x.val * χ y.val := by
    change (∏ i : Fin 2, χ ((pairAt d x y).2 i).first) = _
    rw [Fin.prod_univ_two]
    rfl
  have hw : tags W (pairAt d x y) = W ∘ (fun _ => 0) := by
    funext i
    fin_cases i <;> rfl
  have h₁ := hs 2 (fun _ => 0) unitPair unitPair_injective d
  have h₂ := congrArg φ (u.norm_pair M)
  rw [map_mul,map_pow,map_one] at h₂
  rw [read,functional_word,value,ite_eq_left hx,moment,hu,pair_locations,hw,map_mul,map_mul]
  change φ (χ d.val)^2 * (φ (u.norm M)^2 * ((φ (χ x.val) * φ (χ y.val)) *
      φ (kernel a M (W ∘ fun _ : Fin 2 => 0) (region (d.val • unitPair))))) = _
  rw [mul_left_comm,mul_left_comm (φ (χ d.val)^2),h₁,mul_left_comm,h₂,mul_one]

theorem couple (hs : u.Scales M φ) (x y : Spacing) :
    Network.Flow.Mark.moment H (Frame.couple x y) = φ (χ x.val) * φ (χ y.val) := by
  have h := u.pair_read M φ hs Frame.unit.2 x y
  rw [show Frame.unit.2.val = 1 from rfl,u.charge_one,map_one,one_pow,one_mul] at h
  exact h

theorem carries (J : Type) [CommRing J] [Algebra ℝ J] (g : Signed (Fin 2)) : Network.Flow.Mark.Carries (phi J) g := by
  intro i
  rw [phi,phi,Network.Flow.Mark.word_leaf,Network.Flow.Mark.word_leaf,
    Network.Flow.Mark.sign_token]

variable {κ : Type} (F : Network.Flow.Frame κ) (k : ℕ)

theorem probe_zero (hs : u.Scales M φ) :
    φ (χ F.ratio.val)^(2*k) * view H (far F k 0) (phi J 0) = 1 := by
  let d : Spacing := ⟨F.ratio.val^k,pow_pos F.ratio.property _⟩
  have h := u.pair_read M φ hs d Frame.unit.2 Frame.unit.2
  change φ (χ (F.ratio.val^k))^2 * _ = φ (χ 1) * φ (χ 1) at h
  rw [u.charge_pow M _ F.ratio.property,map_pow,← pow_mul,mul_comm k,
    u.charge_one,map_one,mul_one] at h
  refine Eq.trans (congrArg (φ (χ F.ratio.val)^(2*k) * ·) ?_) h
  change H (word J (far F k 0) * phi J 0) = H (word J (pairAt d Frame.unit.2 Frame.unit.2))
  rw [far,phi,Network.Flow.Mark.word_leaf,Network.Flow.Mark.word_leaf,mul_comm]
  exact congrArg H (Fin.prod_univ_two
    (fun i => token J ((pairAt d Frame.unit.2 Frame.unit.2).2 i).pin)).symm

theorem probe (hs : u.Scales M φ) (i j : Fin 2) :
    φ (χ F.ratio.val)^(2*k) * view H (far F k i) (phi J j) = if i = j then 1 else 0 := by
  let z : Network.Flow.Sphere := (Pi.single 0 (F.ratio.val^k),Frame.unit.2)
  by_cases hij : i = j
  · subst j
    have he := (carries J Network.Flow.Mark.swap).equal («B» := F.ratio) (u.keeps M φ Network.Flow.Mark.swap) z i 0 0
    rw [pow_zero] at he
    change view H (far F k i) (phi J i) = view H (far F k 0) (phi J 0) at he
    rw [he,ite_eq_left rfl]
    exact u.probe_zero M φ F k hs
  have he := (carries J Network.Flow.Mark.mirror).off («B» := F.ratio) (u.keeps M φ Network.Flow.Mark.mirror) z i j hij 0
  rw [pow_zero] at he
  change view H (far F k i) (phi J j) = 0 at he
  rw [he,mul_zero,ite_eq_right hij]

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
