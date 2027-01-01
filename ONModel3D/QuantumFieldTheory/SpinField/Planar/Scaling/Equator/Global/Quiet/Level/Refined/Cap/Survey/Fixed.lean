module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Stable
import Mathlib.Tactic.Positivity

/-! The complete finite mesh gives one stable test of fixed polynomial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s

local notation "E₁" => ball c b
local notation "T₁" => ring c i o

variable [TopologicalSpace.SeparableSpace H]

theorem bound (h : Read.Dyadic.Detects M Ω) (ht : M T ≤ B)
    (ha : ∀ p ∈ T, M (ball p (2*(a/8))) ≤ B)
    (w : Measurement M y Ω u a E T D f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp r →
      ‖Y Ω‖ = 1 → ∀ g, Measurement M (Y Ω) Ω u a E T D g →
        |Window.read u a E D g| ≤ C * r^31 := by
  classical
  let J := {z : Finset (Finset ι) × Finset ι × Finset ι //
    Cut (wide u a D) (· ⊆ index (envelope u) D T) z.1 {z.2.1} {z.2.2}}
  have hJ (z : J) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ Y ∈ B.commutant,
      ‖Y‖ ≤ Real.exp r → ‖Y Ω‖ = 1 →
      ∀ g, Restricted (algebra M (envelope u) D) (Y Ω) Ω (wide u a D)
        (index (envelope u) D T) g →
        |four g z.val.1 {z.val.2.1} {z.val.2.2}| ≤ C * r^31 := by
    obtain ⟨C,hC,hg⟩ := Plate.growth w.chart (Circles.ball 0 (Cell.chart_pos w.ratio))
      w.circles w.belt (div_pos w.step (by norm_num)) w.tiles h ha z.property
    refine pair w.tested.base ?_ z.property hg hC
    rwa [w.belt.algebra_eq w.chart]
  let C := ∑ z : J, (hJ z).choose
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => (hJ z).choose_spec.1
  refine ⟨Plate.price (sheets u a D) * C,mul_nonneg (Plate.price_nonneg _) hC,fun r hr Y hy hn hx g m => ?_⟩
  rw [mul_assoc]
  have hd : Valuation.Separation (wide u a D) (fun _ _ => False) :=
    ⟨fun h => h.1,fun h => Cell.apart.flip h,fun h => h.elim,fun h => h.elim⟩
  refine Plate.edge hd (mul_nonneg hC (pow_nonneg (zero_le_one.trans hr) _)) ?_ m.far m.support _
  intro Z i j hh
  let z : J := ⟨(Z,i,j),hh⟩
  have hz : (hJ z).choose ≤ C := Finset.single_le_sum
    (f := fun z : J => (hJ z).choose) (fun z _ => (hJ z).choose_spec.1) (Finset.mem_univ z)
  exact ((hJ z).choose_spec.2 r hr Y hy hn hx g m.tested).trans
    (mul_le_mul_of_nonneg_right hz (pow_nonneg (zero_le_one.trans hr) _))

theorem test (m : State G y s) (hr : Read.Dyadic.Regional G)
    (w : Fixture W y G.vacuum u c b δ i o a D f) (hi : W (envelope u) ≤ B)
    (hb : ∀ p ∈ T₁, W (ball p (2*(a/8))) ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ Fast.Test B G.vacuum (form W G.vacuum u a E₁ T₁ D) C 31 := by
  have hd := (Read.Dyadic.detects m.net m.circles hr).placed m.scale
  have hl : W T₁ ≤ B :=
    ((m.net.placed m.scale).planar.isotone (sdiff_subset.trans w.pair.room)).trans hi
  have ha := fun (x : H) (hx : Blend.Prepared B G.vacuum x) =>
    measure w hb hd (Reading.Detects.placed m.vacuum m.scale) hx
  obtain ⟨C,hC,hh⟩ := bound hd hl hb w.trimmed
  refine ⟨C,hC,affine w.trimmed hl ha,?_,fun _ => stable m hr w hi hb⟩
  intro r hr Y hy hn hx
  obtain ⟨g,hg⟩ := ha (Y G.vacuum) ⟨_,hy,rfl⟩
  rw [ray_unit hx] at hg
  rw [unit hg]
  exact hh r hr Y hy hn hx g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
