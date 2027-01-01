module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two forms differ by the actual modular difference on every unit vector. A common great reflection controls exterior preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Read.Cut (outer)

omit [TopologicalSpace.SeparableSpace H] in
theorem pair (M : Set ℂ → VonNeumannAlgebra H) (c : ℂ) {i b o : ℝ}
    (hi : M (ball c i) ≤ M (ball c b)) (ho : M (ball c b) ≤ M (ball c o))
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (u : ℝ) (d : ℕ → ℝ) :
    Window.outerForm M Ω u d c b i o x = other (M (ball c b)) x Ω
      (Window.innerForm M Ω u d c b i o x) := by
  have h₁ := Local.rail_eq (Ω := Ω) (P := M (ball c i)) (Q := M (ball c b))
    (R := M (ball c o)) hx rfl rfl rfl
  have h₂ := Local.rail_eq (Ω := Ω) hx
    (Local.opposite (Q := M (ball c o)) (P := M (ball c b)) rfl)
    (Local.opposite (Q := M (ball c b)) (P := M (ball c i)) rfl)
    (Local.opposite (Q := M (ball c o)) (P := M (ball c i)) rfl)
  rw [Local.reversed hi ho hx,Local.reversed hi ho hΩ] at h₂
  unfold Window.outerForm Window.innerForm Window.form Window.head other
  rw [h₁,h₂]
  ring

structure SphereLimit (G : Ground H) (X : ℕ → H) (x : H) : Prop where
  prepare : ∀ R : ℝ, 0 < R → ∃ C : ℝ, Stream (planeNet G.net (ball 0 R)) G.vacuum X x C
  great : ∀ (w : ℂ) {r : ℝ}, 0 < r → r^2 = 4 + ‖w‖^2 →
    ∃ v : Motion H, v G.vacuum = G.vacuum ∧ v x = x ∧ (∀ n, v (X n) = X n) ∧
      ∀ A : Set ℂ, IsOpen A → w ∉ A →
        conjugate v (planeNet G.net A) = planeNet G.net (Corner.circle w r '' A)

omit [TopologicalSpace.SeparableSpace H] in
theorem SphereLimit.outside (h : SphereLimit G X x)
    (m : Seamless M₀) (hc : Corner.Circles G) (c : ℂ) (hd : 0 < d) :
    ∃ C, Stream (M₀ (ball c d)).commutant G.vacuum X x C := by
  let r := Real.sqrt (4 + ‖c‖^2)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨v,hv,hx,hX,he⟩ := h.great c hr (Real.sq_sqrt (by positivity))
  have hw : c ∉ outer c d := fun ha => ha (mem_closedBall_self hd.le)
  let R := r^2/d + dist c 0
  obtain ⟨C,hs⟩ := h.prepare R (by unfold R; positivity)
  have hi : Corner.circle c r '' outer c d ⊆ ball 0 R := by
    rintro _ ⟨z,hz,rfl⟩
    have hu : d < dist z c := lt_of_not_ge fun h => hz (mem_closedBall.mpr h)
    rw [mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ c _) (add_lt_add_of_lt_of_le ?_ le_rfl)
    rw [Corner.circle,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      Corner.flip_norm,← dist_eq_norm,← div_eq_mul_inv]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hr) hd hu
  have hm := he _ isClosed_closedBall.isOpen_compl hw
  rw [Read.Price.disk m hc c hd]
  exact ⟨C,hs.unit,hs.units,hs.positive,hs.limit,
    Prepares.transport v hv hm hx (hs.original.mono (m.planar.isotone hi) le_rfl),
    fun n => Prepares.transport v hv hm (hX n) ((hs.prepares n).mono (m.planar.isotone hi) le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
