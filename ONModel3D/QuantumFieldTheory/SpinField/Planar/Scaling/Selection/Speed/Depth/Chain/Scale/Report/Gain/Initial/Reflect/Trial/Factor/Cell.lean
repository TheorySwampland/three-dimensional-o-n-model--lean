module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
import Mathlib.Tactic.Linarith

/-! A single step of the spin sampling order. T contains the cell i
being sampled and the cells still to come. Only earlier spins, the
current cell and the letter at i enter its local energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root.Block (tile region index)
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root
open scoped InnerProductSpace
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L : ℕ} {P : Sensor A 0 L}
    {T : Finset Site} {i : Site} {x y : Site → A} {σ τ : Ω}

/-- Contribution of cell i to the logarithmic integral. -/
def increment (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) (i : Site) (σ : Ω) : ℝ :=
  load P x T σ - load P x (T.erase i) σ

/-- The bonds incident to i and disjoint from the still unknown cells,
together with the letter weight of i. -/
def siteLog (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) (i : Site) (σ : Ω) : ℝ :=
  Real.log (rimWeight (tile 0 L i) (region 0 L (T.erase i)) σ) + Real.log ((P.read σ i).mass (x i))

/-- Conditional density of the current cell relative to independent
uniform spins on that cell. -/
def density (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) (i : Site) (σ : Ω) : ℝ :=
  Real.exp (siteLog P x T i σ - increment P x T i σ)

theorem density_pos (P : Sensor A 0 L) (x : Site → A) (T : Finset Site) (i : Site) (σ : Ω) :
    0 < density P x T i σ := Real.exp_pos _

theorem increment_notMem (P : Sensor A 0 L) (x : Site → A) (hi : i ∉ T) (σ : Ω) :
    increment P x T i σ = 0 := by rw [increment,erase_eq_of_notMem hi,sub_self]

theorem increment_congr (P : Sensor A 0 L) (x : Site → A)
    (h : ∀ z, index 0 L z ∉ T.erase i → σ z = τ z) :
    increment P x T i σ = increment P x T i τ := by
  rw [increment,increment,load_congr P x T (fun z hz => h z fun ht => hz (mem_erase.mp ht).2),
    load_congr P x _ h]

private theorem bond_near (e : Site × Fin 3) (j : Fin 3) :
    |e.1 j - (target e) j| ≤ 1 ∧ |(target e) j - e.1 j| ≤ 1 := by
  have hs : (target e) j - e.1 j = (Pi.single e.2 1 : Site) j := by simp [target]
  have hb : 0 ≤ (Pi.single e.2 1 : Site) j ∧ (Pi.single e.2 1 : Site) j ≤ 1 := by
    by_cases hj : j = e.2
    · subst j
      simp
    · simp [hj]
  rw [abs_le,abs_le]
  omega

theorem siteLog_congr (P : Sensor A 0 L) (hx : x i = y i)
    (hs : ∀ z, index 0 L z ∉ T.erase i → (∀ j, |index 0 L z j - i j| ≤ 1) → σ z = τ z) :
    siteLog P x T i σ = siteLog P y T i τ := by
  have same {z : Site} (hz : z ∈ tile 0 L i) : ∀ j, |index 0 L z j - i j| ≤ 1 := by
    simp [Block.mem_tile.mp hz]
  have next {z w : Site} (hz : z ∈ tile 0 L i) (hw : ∀ j, |w j - z j| ≤ 1) :
      ∀ j, |index 0 L w j - i j| ≤ 1 := by
    intro j
    have h := index_near (L := L) hw j
    rw [Block.mem_tile.mp hz] at h
    rw [abs_le]
    omega
  have hr : (P.read σ i).mass (y i) = (P.read τ i).mass (y i) :=
    P.support i (y i) fun z hz => hs z (fun h => (mem_erase.mp h).1 (Block.mem_tile.mp hz)) (same hz)
  rw [siteLog,siteLog,hx,hr,rimWeight,rimWeight,Real.log_exp,Real.log_exp]
  refine congrArg (· + _) (congrArg (_ * ·) (sum_congr rfl fun e he => ?_))
  obtain ⟨hi,hn⟩ := mem_sdiff.mp he
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr hn)
  have a := hs e.1 (mt Block.mem_region.mpr h₁)
  have b := hs (target e) (mt Block.mem_region.mpr h₂)
  rcases mem_incident.mp hi with h | h
  · have hv := (mem_union.mp h).resolve_right h₁
    rw [a (same hv),b (next hv fun j => (bond_near e j).2)]
  · have hv := (mem_union.mp h).resolve_right h₂
    rw [a (next hv fun j => (bond_near e j).1),b (same hv)]

theorem density_congr (P : Sensor A 0 L) (x : Site → A)
    (h : ∀ z, index 0 L z ∉ T.erase i → σ z = τ z) :
    density P x T i σ = density P x T i τ := by
  rw [density,density,siteLog_congr P (x := x) (y := x) rfl (fun z hz _ => h z hz),
    increment_congr P x h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
