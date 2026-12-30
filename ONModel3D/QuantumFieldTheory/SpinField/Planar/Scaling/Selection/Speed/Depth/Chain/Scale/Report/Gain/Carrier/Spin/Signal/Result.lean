module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Stable
import Mathlib.Tactic.Linarith

/-! A sufficiently wide block admits the same stationary matrices
for the visible coefficient recursion and for detector calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter MeasureTheory Critical Stress NonGaussian Reference Contact
open Equator.Rigid (normalizedLaw normalizedKernel)
open Selection.Network.Height.Window (readings synth outer)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Selection.Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open ContinuousLinearMap (adjoint)
open Recursion (Rigid Visible testRows)
open Recursion.Hop (states evenHop evenHop_columns bandModes highRate wideRow coefficientMap wide_rigid)
open scoped Classical Topology RealInnerProductSpace

section Kernel

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m : ℕ} {Δ q : ℝ} (v : Model Q Δ m A) (hj : Joint Q) {R c : Spacing}
    (hm : 8 ≤ width m) (hc : c.val ≤ R.val) [FiniteDimensional ℝ (low Q Δ q)]
    {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit))

local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed
local notation "M" => fixedMatrix v.system hj v.orthogonal hm hc e F Y

def fixedKernel : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert v.q :=
  stationaryKernel P (initial v hm hc F) M

def stationaryPanel (J : Finset (Probe.Index A)) : ℕ → (I → ℝ) →L[ℝ] ↥J → ℝ :=
  testRows (panel (model_positive v) v.homogeneous (fixedKernel v hj hm hc e F Y)) J

end Kernel

section Reduced

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m : ℕ} {Δ : ℝ} {v : Model Q Δ m A}
    {I : Type} [Fintype I] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {κ C t γ : ℝ}
    {U : (I → ℝ) →ₗ[ℝ] Hilbert v.q} {M : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    {T : H →L[ℝ] H} {J : Type*} {u : J → H →L[ℝ] ℝ} {a : J → ℝ}

local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed

private theorem reduced_visible [CompleteSpace H] [Fintype J] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E ≃L[ℝ] (I → ℝ))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hκ : 0 < κ) (hq : Lower v.q κ)
    (hu : ∀ x, U x ∈ symmetricSubspace v)
    {f : E →L[ℝ] H} {R : H →L[ℝ] E} {X : ℕ → E →L[ℝ] H}
    (hL : ColumnBounds (model_positive v) (stationaryKernel P U M))
    (hm : Corresponds v U (f.comp b.symm.toContinuousLinearMap) u a) (h : Recursion.Columns T u a t)
    (hγ₀ : 0 ≤ γ) (hγ : t*Real.exp γ < 1) (ha : ∀ i, 1 ≤ a i)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : ρ*Real.exp γ < 1)
    (hX : ∀ l, ‖X l‖ ≤ C*ρ^l) (hM : M = Recursion.inBasis b (fun l => R.comp (X l)))
    (hx : X = Recursion.Hop.reduce T f R) :
    ∃ j : Finset (Probe.Index A),
      Visible M (testRows (panel (model_positive v) v.homogeneous (stationaryKernel P U M)) j) γ := by
  subst X
  exact visible_in_basis b hν hS hp hQ he hκ hq hu hL hm h hγ₀ hγ ha hρ hs hX hM rfl (fun _ => rfl)

end Reduced

theorem resolution {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ q : ℝ} {R : Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (a : Sample ν (normalizedKernel Q))
    (hΔ : 1/2 < Δ) (hR : R.val ≤ 1) (hr : 3 < q) (hlow : low Q Δ q = low Q Δ 3)
    [FiniteDimensional ℝ (low Q Δ q)] :
    ∀ᶠ m : ℕ in atTop, ∃ (hm : 8 ≤ width m), ∃ γ₀ > (0:ℝ),
    ∀ {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]
      {κ : ℝ} {c : Spacing} {r : ℕ} (v : Model Q Δ m A) (u : Low.Setup v r),
      Low.Outer v → 0 < κ → Lower v.q κ →
      ∀ (hc : c.val ≤ R.val) (e : OrthonormalBasis I ℝ (low Q Δ q))
        (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit)),
        let f := synth e (Selection.Network.Height.Window.inner v.system (hc.trans hR) ∘ F)
        let g := adjoint (synth e (Selection.Network.Height.Window.outer v.system ∘ Y))
        ‖f‖ ≤ 2 → ‖g‖ ≤ 2 → ‖g.comp f-1‖ ≤ 1/4 →
        (m:ℝ)^q*‖g-(low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
        (∀ i : I, initial v hm hc F (Pi.single i 1) ∈ symmetricSubspace v) →
        ColumnBounds (model_positive v) (fixedKernel v hj hm hc e F Y) →
        let M := fixedMatrix v.system hj v.orthogonal hm hc e F Y
        let L := fixedKernel v hj hm hc e F Y
        ∀ γ, 0 ≤ γ → γ ≤ γ₀ →
          Rigid M γ ∧ (∃ J, Visible M (stationaryPanel v hj hm hc e F Y J) γ) ∧
          ∀ x : I → ℝ, x ≠ 0 → x = ∑' n, M n x →
            ∃ z : Fin r → ℝ, z ≠ 0 ∧ (∑' n, L n x) = (u.potential z).val := by
  filter_upwards [wide_rigid s hj ho a hΔ hR hr hlow] with m hm
  obtain ⟨hm,t,ht,γ₀,hγ₀,hwide⟩ := hm
  refine ⟨hm,γ₀,hγ₀,?_⟩
  intro A I _ _ _ _ _ κ c r v u he hκ hq hc e F Y f g hf hg hclose hd hu hL M L γ hγ hγ'
  let f' := wallMap s e hc F
  let g' := wideRow R g
  have hw := hwide (vacuum_fixed s ho) (Annulus.Symmetry.Physical.Vacuum.norm_one s)
    (wallMap_contract s e hc hR F) hf hg hclose hd
  obtain ⟨h₁,h₂,h₃⟩ := hw.2 γ hγ hγ'
  have hu' := initial_mem v hm hc F hu
  have hcol := evenHop_columns s hj ho a hΔ hr hlow hm
  have hmatch := corresponds v hm hc e F he hu' a hΔ
  rw [inputColumn_eq] at hmatch
  have ha (i) : 1 ≤ (width m:ℝ)^(3-(bandModes s).degree i) :=
    Real.one_le_rpow (one_lt_two.trans v.wide).le (sub_nonneg.mpr ((bandModes s).range i).2)
  obtain ⟨J,hJ⟩ := reduced_visible e.toBasis.equivFunL hν hS hp hQ he hκ hq hu' hL hmatch hcol
    hγ h₂ ha ht.1 h₁ hw.1 (R := coefficientMap f' g') rfl rfl
  exact ⟨h₃.inBasis e.toBasis.equivFunL,⟨J,hJ⟩,
    separates u hν hS hp hQ he hκ hq hu' hL hγ hJ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
