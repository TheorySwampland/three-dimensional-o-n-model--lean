module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Retune
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Inner
import Mathlib.Tactic.Linarith

/-! Smoothness of ordinary magnetic kernels gives weak continuity in an enlarged satellite cloud for every inner state. -/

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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)

variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open Network.Flow (Family)
open Network.Flow.Mark (view view_word word Space)
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Short (units locations moment_join)
open Letter.Period.Magnetic.Short.Free (Fields functional_word join_location)
open Critical (Spacing)

variable {J : Type} [CommRing J] [Algebra ℝ J] {α : ℝ}
    (U : Fields a α) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
local notation "H" => U.read M φ
local notation "χ" => U.charge M


open Network.Flow.Mark (Interior)
open Network.Flow (join)
open QFTInfra.Foundation (radius)
open Smooth (separated)
open Short.Spin (label)

variable {κ : Type} {F : Network.Flow.Frame κ} {j : ℕ}
    {Y : ℕ → Cloud q} (c : Fin q → Fin 2) (d : Spacing)
    (hx : Spread F x j) (hy : ∀ n, Spread F (Y n) j)
    (ht : Tendsto Y atTop (𝓝 x))

theorem apart_inner {w : Family} (hw : Interior w) (hr : ∀ i, radius (w.2 i).center < 1)
    (hx : Spread F x j) : Function.Injective (Fin.append x (locations w)) := by
  refine Fin.append_injective_iff.mpr ⟨(Fin.cons_injective_iff.mp hx.origin).2,hw.2,?_⟩
  intro i l he
  have ho := hx.gap i
  rw [he] at ho
  exact ho.not_ge ((hr l).le.trans (le_add_of_nonneg_right
    (mul_nonneg zero_le_two (Network.Flow.Slot.scale F j).property.le)))

include ht in
theorem append_limit (z : Cloud n) :
    Tendsto (fun i => region (Fin.append (Y i) z)) atTop (𝓝 (region (Fin.append x z))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨i,l⟩ := i
  cases i using Fin.addCases with
  | left i =>
    simp only [region,Fin.append_left]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) l
  | right i =>
    simp only [region,Fin.append_right]
    exact tendsto_const_nhds

theorem fixed_read {w : Family} (hw : Interior w) (hr : ∀ i, radius (w.2 i).center < 1)
    (hx : Spread F x j) :
    Network.Flow.Mark.view H (exteriorWord x c d) (word J w) =
      (φ (U.norm M)^(q+w.1) * (φ (χ d.val ^ q * units χ w))) *
      φ (Smooth.kernel a M (Fin.append (label U.spectrum U.seed ∘ c)
        (Short.tags (label U.spectrum U.seed) w)) (region (Fin.append x (locations w)))) := by
  let E := exteriorWord x c d
  have hi : Function.Injective (locations (join E w)) := by
    rw [join_location]
    exact apart_inner hw hr hx
  have he : units χ E = χ d.val ^ q := by
    change (∏ _ : Fin q, χ d.val) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  change Network.Flow.Mark.view H E _ = _
  rw [view_word,Fields.read,functional_word,Short.Free.value,ite_eq_left hi,moment_join,he,
    map_mul φ (_ * _),mul_assoc]
  rfl

include hx hy ht

theorem word_limit {w : Family} (hw : Interior w) (hr : ∀ i, radius (w.2 i).center < 1)
    (L : Dual ℝ J) :
    Tendsto (fun i => L (Network.Flow.Mark.view H (exteriorWord (Y i) c d) (word J w))) atTop
      (𝓝 (L (Network.Flow.Mark.view H (exteriorWord x c d) (word J w)))) := by
  let f := Fin.append (label U.spectrum U.seed ∘ c) (Short.tags (label U.spectrum U.seed) w)
  let z := φ (U.norm M)^(q+w.1) * φ (χ d.val ^ q * units χ w)
  let T := L.comp ((LinearMap.mulLeft ℝ z).comp φ.toLinearMap)
  have hs : region (Fin.append x (locations w)) ∈ separated _ := apart_inner hw hr hx
  simp only [fixed_read U φ c d hw hr hx,fun i => fixed_read U φ c d hw hr (hy i)]
  exact ((Smooth.kernel_smooth a M U.prepared.available f T).continuousOn.continuousAt
    (Smooth.open_separated.mem_nhds hs)).tendsto.comp (append_limit ht (locations w))

theorem inner_limit {v : Space J} (hv : v ∈ localSpan J) :
    ∀ L : Dual ℝ J, Tendsto (fun i => L (Network.Flow.Mark.view H (exteriorWord (Y i) c d) v)) atTop
      (𝓝 (L (Network.Flow.Mark.view H (exteriorWord x c d) v))) := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w,⟨hw,hr⟩,rfl⟩ := hz
    exact word_limit U φ c d hx hy ht hw hr
  | zero =>
    intro L
    simp only [map_zero]
    exact tendsto_const_nhds
  | add _ _ _ _ hp hq =>
    intro L
    simp only [map_add]
    exact (hp L).add (hq L)
  | smul b _ _ ih =>
    intro L
    simp only [map_smul,smul_eq_mul]
    exact ih (L.comp (LinearMap.mulLeft ℝ b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
