module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Column
public import UniqueCFT.Analysis.Rigidity.Ward.ShellIdentity
public import UniqueCFT.Analysis.Rigidity.Ward.ShellMap

/-! The insertion next to a neutral label as a map from columns to rows at energy three,
and the flux of its neutral part through a shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open UniqueCFT.Rigidity.Ward (annulus logRadius projected)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral)

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (u : Fin r → Jet ℂ n)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (V : Spectrum s 3)

/-- Rows of jets at energy three. -/
abbrev Rows (v : Model Q Δ m A) (n : ℕ) := Band.EnergyIndex v 3 3 → Jet ℂ n

section Matrix

variable {J K : Type} [Fintype J] [Fintype K]

def rowLinear (G : J → K → Jet ℂ n) : (K → Jet ℂ n) →ₗ[ℝ] (J → Jet ℂ n) :=
  (Matrix.of G).mulVecLin.restrictScalars ℝ

def rowOuter (n : ℕ) (J K : Type) [Fintype J] [Fintype K] :
    (J → K → Jet ℂ n) →ₗ[ℝ] ((K → Jet ℂ n) →L[ℝ] (J → Jet ℂ n)) where
  toFun G := LinearMap.toContinuousLinearMap (rowLinear G)
  map_add' G H := by
    refine ContinuousLinearMap.ext fun c => ?_
    exact Matrix.add_mulVec (Matrix.of G) (Matrix.of H) c
  map_smul' t G := by
    refine ContinuousLinearMap.ext fun c => ?_
    exact Matrix.smul_mulVec t (Matrix.of G) c

/-- A matrix of jets from columns to rows, depending linearly on the matrix. -/
def rowMap (n : ℕ) (J K : Type) [Fintype J] [Fintype K] :
    (J → K → Jet ℂ n) →L[ℝ] (K → Jet ℂ n) →L[ℝ] (J → Jet ℂ n) :=
  LinearMap.toContinuousLinearMap (rowOuter n J K)

theorem rowMap_apply (G : J → K → Jet ℂ n) (c : K → Jet ℂ n) (j : J) :
    rowMap n J K G c j = ∑ i, G j i*c i := rfl

end Matrix

/-- Neutral labels as rows at energy three. -/
def neutralRows : (Fin r → Jet ℂ n) →L[ℝ] Rows v n :=
  rowMap n (Band.EnergyIndex v 3 3) (Fin r) fun j q => (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val

theorem neutralRows_injective (h : Available s) : Function.Injective (neutralRows p w ψ V) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  exact neutral_injective p h (lower a M ψ) V fun j => congrFun hc j

/-- One left inverse of the neutral rows. -/
def neutralPart (h : Available s) : Rows v n →L[ℝ] (Fin r → Jet ℂ n) :=
  LinearMap.toContinuousLinearMap (LinearMap.exists_leftInverse_of_injective
    (neutralRows p w ψ V).toLinearMap (LinearMap.ker_eq_bot.mpr (neutralRows_injective p w ψ V h))).choose

theorem neutralPart_rows (h : Available s) (c : Fin r → Jet ℂ n) :
    neutralPart p w ψ V h (neutralRows p w ψ V c) = c :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (neutralRows p w ψ V).toLinearMap
    (LinearMap.ker_eq_bot.mpr (neutralRows_injective p w ψ V h))).choose_spec c

/-- The rows of the insertion next to columns of neutral labels. -/
def legMap (x : Vector) : (Fin r → Jet ℂ n) →L[ℝ] Rows v n :=
  rowMap n (Band.EnergyIndex v 3 3) (Fin r) fun j i => legJet p w ψ u V j (neutral p w i) x

theorem legTable_continuous (h : Available s) : ContinuousOn
    (fun (x : Vector) (j : Band.EnergyIndex v 3 3) (i : Fin r) => legJet p w ψ u V j (neutral p w i) x) {x : Vector | x ≠ 0} :=
  continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun i => legJet_continuous p h V j (neutral p w i)

theorem legMap_continuous (h : Available s) : ContinuousOn (legMap p w u ψ V) {x : Vector | x ≠ 0} :=
  (rowMap n (Band.EnergyIndex v 3 3) (Fin r)).continuous.comp_continuousOn (legTable_continuous p w u ψ V h)

/-- The neutral flux of the insertion through a shell. -/
def legFlux (h : Available s) (χ : Vector → ℝ) : ℝ → (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n) :=
  annulus χ (projected (neutralPart p w ψ V h) (legMap p w u ψ V))

variable {p w u ψ}

theorem leg_annulus (h : Available s) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (c : Fin r → Jet ℂ n)
    (t : ℝ) {G : Fin r → Fin r → Jet ℂ n} (hG : ∀ (j : Band.EnergyIndex v 3 3) (i : Fin r),
      annulus χ (legJet p w ψ u V j (neutral p w i)) t =
        ∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*G q i) :
    annulus χ (fun x => legMap p w u ψ V x c) t = neutralRows p w ψ V (columnMatrix G c) := by
  let g (x : Vector) (j : Band.EnergyIndex v 3 3) (i : Fin r) := legJet p w ψ u V j (neutral p w i) x
  let Θ : (Band.EnergyIndex v 3 3 → Fin r → Jet ℂ n) →L[ℝ] Rows v n :=
    (ContinuousLinearMap.apply ℝ (Rows v n) c).comp (rowMap n (Band.EnergyIndex v 3 3) (Fin r))
  have hg := legTable_continuous p w u ψ V h
  have h₁ : annulus χ (fun x => legMap p w u ψ V x c) t = Θ (annulus χ g t) :=
    (UniqueCFT.Rigidity.Ward.annulus_map hχ hg Θ t).symm
  have h₂ (j i) : annulus χ g t j i = annulus χ (legJet p w ψ u V j (neutral p w i)) t :=
    UniqueCFT.Rigidity.Ward.annulus_map hχ hg ((ContinuousLinearMap.proj («R» := ℝ)
      («φ» := fun _ : Fin r => Jet ℂ n) i).comp (ContinuousLinearMap.proj («R» := ℝ)
        («φ» := fun _ : Band.EnergyIndex v 3 3 => Fin r → Jet ℂ n) j)) t
  rw [h₁]
  funext j
  change ∑ i, annulus χ g t j i*c i = ∑ q, _*∑ i, G q i*c i
  simp only [h₂,hG,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => mul_assoc _ _ _

theorem leg_neutral (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Round v χ) {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ)
    (c : Fin r → Jet ℂ n) (t : ℝ) : neutralRows p w ψ V (neutralPart p w ψ V h
      (annulus χ (fun x => legMap p w u ψ V x c) t)) = annulus χ (fun x => legMap p w u ψ V x c) t := by
  obtain ⟨G,hG⟩ := leg_range p hu h hν hS hf hQ hχ hs hγ t
  rw [leg_annulus V h hχ c t fun j i => hG V j i,neutralPart_rows]

theorem legFlux_power (hu : Moves a M w ψ u) (h : Available s) {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ) {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (d : ℕ) :
    legFlux p w u ψ V h χ (logRadius b⁻¹ d) = columnMatrix fun j i => slotMatrix w ψ γ d j i-γ j i := by
  ext1 c
  have h₁ := UniqueCFT.Rigidity.Ward.annulus_project (neutralPart p w ψ V h) hχ
    (legMap_continuous p w u ψ V h) (logRadius b⁻¹ d) c
  rw [leg_annulus V h hχ c _ fun j i => (leg_slope p hu h hχ hγ V j i d).symm,neutralPart_rows] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
