module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed reading is stable along every uniformly prepared family. -/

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

theorem stream (hx : ‖x‖ = 1) (hy : ∀ n, ‖X n‖ = 1) (hh : ∀ n, Prepares B Ω (X n) C)
    (ht : Tendsto X atTop (𝓝 x)) : Stream B Ω X x (|C|+1) := by
  refine ⟨hx,hy,by positivity,ht,?_,fun n => (hh n).mono le_rfl
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩
  intro k hk
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₂ := zero_lt_one.trans_le h₁
  have h₃ := Real.log_nonneg h₁
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht _ (one_div_pos.mpr h₂)).exists
  obtain ⟨Y,hY,h₄,h₅⟩ := (hh n).mono le_rfl (le_abs_self C) k hk
  rw [dist_comm,dist_eq_norm] at hn
  refine ⟨Y,hY,h₄,(norm_sub_le_norm_sub_add_norm_sub x (X n) (Y Ω)).trans
    ((add_le_add hn.le h₅).trans ?_)⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h₃]) h₂.le

variable [TopologicalSpace.SeparableSpace H]

theorem stable (m : State G y s) (hr : Read.Dyadic.Regional G)
    (w : Fixture W y G.vacuum u c b δ i o a D f) (hi : W (envelope u) ≤ B)
    (hb : ∀ p ∈ T₁, W (ball p (2*(a/8))) ≤ B) (hx : ‖x‖ = 1) :
    Fast.StableAt B G.vacuum (form W G.vacuum u a E₁ T₁ D) x := by
  intro X C hy hp ht
  have h := stream hx hy hp ht
  have hΩ := w.mesh.tested.base.vacuum.unit
  have hd := div_pos w.mesh.step (by norm_num : (0:ℝ)<8)
  have hv := Window.detected (Reading.Detects.placed m.vacuum m.scale) T₁ hd
  have h₀ : Window.Atoms W x T₁ (a/8) := fun p hp _ _ _ hg =>
    (Passage.scaled m.net m.circles hr m.scale hg hd (h.mono (hb p hp))).finite
  have h₁ (n : ℕ) : Window.Atoms W (X n) T₁ (a/8) := fun p hp _ _ _ hg =>
    (Passage.scaled m.net m.circles hr m.scale hg hd (h.mono (hb p hp))).all n
  obtain ⟨g,hg⟩ := Window.fit w.mesh w.disk w.belt w.margin hx h₀ hv
  choose l hl using fun n => Window.fit w.mesh w.disk w.belt w.margin (hy n) (h₁ n) hv
  rw [unit hg]
  exact (Passage.fixed m.net m.circles hr m.scale h hΩ hi hb hg hl).congr fun n => (unit (hl n)).symm

theorem measure (w : Fixture M y Ω u c b δ i o a D f)
    (hb : ∀ p ∈ T₁, M (ball p (2*(a/8))) ≤ B)
    (hd : Read.Dyadic.Detects M Ω) (hv : Reading.Detects M Ω)
    (hx : Blend.Prepared B Ω x) :
    ∃ g, Measurement M (ray Ω x) Ω u a E₁ T₁ D g := by
  have hΩ := w.mesh.tested.base.vacuum.unit
  have hr := ray_spec hΩ x
  have ht : Blend.Prepared B Ω (ray Ω x) := by
    by_cases he : x = 0
    · rw [ray,ite_eq_left he]
      exact ⟨1,one_mem _,rfl⟩
    rw [← hr.given he]
    exact hx.smul _
  obtain ⟨Y,hY,he⟩ := ht
  have hl := div_pos w.mesh.step (by norm_num : (0:ℝ)<8)
  refine Window.fit w.mesh w.disk w.belt w.margin hr.unit ?_ (Window.detected hv _ hl)
  have hn := hr.unit
  rw [he] at hn ⊢
  exact Window.prepared hd hl (fun p hp => anti (hb p hp) hY) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Survey
end
