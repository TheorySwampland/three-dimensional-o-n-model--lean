module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Guard

/-! A single price applies to the full zero-degree annulus and to all the omitted strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)
local notation "R" => power (Meet.Terminal.rule hi) t

def Guards (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε : ℝ)
    (hi : Meet.Mixing.Interior K) (q : Letters A) (t : ℕ) :=
  ∀ n ≥ 17, Recovery.Layer.Band.Tree.Visits ν q.toMeasure id (power (Meet.Terminal.rule hi) t) n ε

theorem masked (h : Guard ν ε C c) (hv : Guards ν ε hi q t)
    {p n : ℕ} (h₁ : H/2 ≤ p) (hp : p ≤ n) (h₂ : 17 ≤ n)
    (hn : n ≤ H) (hH : H ≤ N) (b : Law A)
    {d : ℝ} (hd : charge C c p n ≤ d) :
    Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q hH p hn d := by
  have hq := h hi q t p n H N hp hn hH (hv n h₂) (Ring.hide b (H/2) R)
    (fun i hi => (ite_eq_right (fun hh => hi (Critical.Cut.box_subset h₁ hh))).symm)
  exact fun T hT g hg => (hq T hT g hg).trans (mul_le_mul_of_nonneg_left hd hT)

theorem strips (h : Guard ν ε C c) (hC : 0 < C) (hc : 0 < c) (k M B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {q : Letters A} {t H N : ℕ},
      Guards ν ε hi q t → j^3 ≤ H → (H:ℝ) ≤ exp (B*(j:ℝ)) → ∀ (hH : H ≤ N) (b : Law A),
      2 * small j ≤ gap k H * width (extent m t) ∧
      Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q hH (H/2) (le_refl H) (base j ^ M) ∧
      ∀ i : Fin (k+1), Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q hH (Cross.low H i)
        (Cross.high_le H i) (base j ^ M) := by
  filter_upwards [cheap hC hc M B,gaps k] with j he hg q t H N hv hj hb hH b
  obtain ⟨h₁,h₂,h₃⟩ := hg H hj
  have hn : H/2 + j^2 ≤ H :=
    (Nat.add_le_add (Cross.low_le H (0 : Fin (k+1))) h₂).trans (Cross.high_le H _)
  refine ⟨enough h₃,masked hi h hv le_rfl (Nat.div_le_self H 2)
    (h₁.trans (Nat.div_le_self ..)) le_rfl hH b (he _ _ hb hn),?_⟩
  intro i
  have hh := Cross.high_le H i
  exact masked hi h hv (Cross.low_le ..) (Nat.le_add_right ..) (h₁.trans (Nat.le_add_left ..))
    hh hH b (he _ _ ((Nat.cast_le.mpr hh).trans hb) (Nat.add_le_add_left h₂ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
