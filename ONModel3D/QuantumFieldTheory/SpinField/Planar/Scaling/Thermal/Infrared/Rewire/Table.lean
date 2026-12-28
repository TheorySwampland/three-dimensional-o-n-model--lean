module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Event

/-! Reflect the components on one side of the cut, keeping every observed
bond and the selected missing sign. This works on the heated graph itself,
including cuts made after a first hole has already been removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Family Cost PinBound region)
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Uncolored (even)
open Exclusion.Delete.Single
open Exclusion.Delete.Bond (chance)
open Exclusion.Colour (Leg)
open XY.Current (internalBonds)
open LayerBridge.Twist (average)

variable {β C : ℝ} {A S U V D T Ω : Finset Site} {s : ℕ} {F : Observable}

private theorem depends (β : ℝ) (hg : Layout A S U V)
    (w : BondState A) (k : Leg) :
    DependsOn (portion (fun _ => β) w k U V) (S : Set Site) := by
  classical
  intro σ τ he
  have ha : ∀ x ∈ A, σ x = τ x := fun x hx => he x (hg.contains hx)
  have hh : Absent w k U V σ ↔ Absent w k U V τ :=
    forall_congr' fun x => forall_congr' fun hx => by
      simp only [Exclusion.Delete.Bond.signed, ha x (hg.near (mem_contacts.mp hx).1)]
  exact if_congr hh (likelihood_depends _ w ha) rfl

private theorem table (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : Family Ω (fun _ : Unit => D) (fun _ => S) (fun _ => T)) (hc : Cost β D S T C)
    (hg : Layout A S U V) (ha : A.Nonempty) (hh : Front Ω S U)
    (hf : DependsOn F ((S \ A : Finset Site) : Set Site)) (hp : ∀ σ, 0 ≤ F σ)
    (w : BondState A) (k : Leg) :
    (∫ σ, portion (fun _ => β) w k U V σ * F σ ∂(XY.freeLaw β D).toMeasure) ≤
      C^2 * ∫ σ, portion (fun _ => β) w k U V σ * F σ ∂(XY.freeLaw β Ω).toMeasure := by
  let J (_ : LatticeBond) := β
  let L := live β D
  let G (σ : SpinConfiguration 2) := portion J w k U V σ * F σ
  let H := test (Λ := Ω) J w k U V F
  have hJ : 0 ≤ J := fun _ => hβ
  have hD : D ⊆ Ω := h.contains ()
  have hS : S ⊆ Ω := (h.observed ()).trans hD
  let o : ↥Ω := ⟨ha.choose, hS (hg.contains ha.choose_spec)⟩
  have hpin : PinBound (Exclusion.Delete.Single.field Ω L) (region Ω S) (region Ω T) C := by
    rw [field_eq β o hD]
    exact hc.pinBound o hD
  have hl (e) (he : e ∈ internalBonds S) : L e = J e := live_eq β (h.observed ()) he
  obtain ⟨q,z,hq⟩ := grouping (V := V) ha hg.near w k.1
  have ht : Continuous H := continuous_test hJ hg.disjoint F.continuous w _
  have hu : average (Exclusion.Delete.Single.field Ω L) (even H) ≤
      C^2 * average (Exclusion.Delete.Single.field Ω J) (even H) :=
    (hq.isRecord (k := k) hg hS hJ hl F.continuous hp hf).average_le
      (hh.graph L) (separates hβ h) hC hpin
  rw [even_average L ht, even_average J ht, mul_left_comm (C^2)] at hu
  have hv : mean Ω L G ≤ C^2 * mean Ω J G := by
    unfold mean Exclusion.Delete.Single.field
    rw [← read_average (Λ := Ω) (fun e => L e.val) k.1 G,
      ← read_average (Λ := Ω) (fun e => J e.val) k.1 G]
    exact le_of_mul_le_mul_left hu zero_lt_two
  have hi : Continuous G := (continuous_portion hg.disjoint hJ w k).mul F.continuous
  have hw : DependsOn G (S : Set Site) := fun _ _ he =>
    congrArg₂ (· * ·) (depends β hg w k he) (hf fun x hx => he x (Finset.mem_sdiff.mp hx).1)
  rw [mean_eq β o hD hi (hw.mono (Finset.coe_subset.mpr (h.observed ()))),
    mean_full β o hi (hw.mono (Finset.coe_subset.mpr hS))] at hv
  exact hv

private theorem missing (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : Family Ω (fun _ : Unit => D) (fun _ => S) (fun _ => T)) (hc : Cost β D S T C)
    (hg : Layout A S U V) (ha : A.Nonempty) (hh : Front Ω S U)
    (hf : DependsOn F ((S \ A : Finset Site) : Set Site)) (hp : ∀ σ, 0 ≤ F σ) (k : Leg) :
    (∫ σ, F σ * chance (fun _ => β) (miss A U V k) σ ∂(XY.freeLaw β D).toMeasure) ≤
      C^2 * ∫ σ, F σ * chance (fun _ => β) (miss A U V k) σ ∂(XY.freeLaw β Ω).toMeasure := by
  have hJ : 0 ≤ fun _ : LatticeBond => β := fun _ => hβ
  have he (B : Finset Site) :
      (∫ σ, F σ * chance (fun _ => β) (miss A U V k) σ ∂(XY.freeLaw β B).toMeasure) =
        ∑ w : BondState A, ∫ σ,
          portion (fun _ => β) w k U V σ * F σ ∂(XY.freeLaw β B).toMeasure := by
    simp only [chance_eq hJ, mul_comm (F _), Finset.sum_mul]
    exact integral_finsetSum _ fun w _ =>
      ((continuous_portion hg.disjoint hJ w k).mul F.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [he, he, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => table hβ hC h hc hg ha hh hf hp w k

theorem restore (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : Family Ω (fun _ : Unit => D) (fun _ => S) (fun _ => T)) (hc : Cost β D S T C)
    (hg : Layout A S U V) (ha : A.Nonempty) (hh : Front Ω S U)
    (hs : cubeWall s ⊆ S \ A) :
    Delete.Loss s (XY.freeLaw β D) (XY.freeLaw β Ω) (4*C^2)
      ((Exclusion.Delete.Bond.law (fun _ => β) (XY.freeLaw β D)).toMeasure.real (four A U V)) :=
  loss (fun _ => hβ) hg.disjoint (sq_nonneg C) fun _ hf hp =>
    missing hβ hC h hc hg ha hh (hf.mono (Finset.coe_subset.mpr hs)) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire
end
