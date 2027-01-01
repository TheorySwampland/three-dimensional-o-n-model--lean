module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real inverse controls every wall at the chosen radius. A smaller exponential allowance is used for positive coefficients only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network Network.Diagram
open Forest (children subtree roots)
open Cut (Atom Key Program Scheme)
open scoped Classical Topology

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s}
    {L k j n : ℕ} {H K D M r η ε : ℝ}
    {U : Scheme s α β κ} {P : Program α β}
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready Safe Margin Inside)
open QFTInfra.Foundation (radius)
variable {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
variable {Ω : Type} [Fintype Ω] {Q : Model Ω}
    {f : Atom (Contact.form t) → Ω → Direction} {g : Contact.Slot t → Direction}

variable [DecidableEq κ] {V : Contact.Realization b t}
    {p : Contact.Words t → Direction} {δ α c : ℝ}

structure Small (b : Book κ) (t : F.Tone) (L j k : ℕ) (H r K ε δ : ℝ)
    (V : Contact.Realization b t) (p : Contact.Words t → Direction) : Prop where
  space : Space b t L j ε
  bounded : (b.scheme (Contact.form t)).Bounded L H
  size : 1 ≤ K
  threshold : 0 ≤ δ
  tolerance : δ ≤ 1
  lower : 0 ≤ r
  upper : r ≤ 1
  data : ∃ ξ M, 0 ≤ ξ ∧ 1 ≤ M ∧ Contact.Initial b t ε j V p K ξ ∧
    Contact.Controlled t ε j k p K M ∧ ξ*Cut.Wall.feeAt κ L H K ≤ 1 ∧
    2*ξ*Cut.Wall.feeAt κ L H K ≤ δ/2 ∧
    r*M ≤ 1 ∧ r*((M*Cut.Wall.feeAt κ L H K)^k*8) ≤ δ/2

namespace Small
variable (h : Small b t L j k H r K ε δ V p)
include h

theorem ordinary (w : Contact.Words t) (hw : Ready ε t j w) :
    testNorm k r (p w) ≤ (2*K)^(w.card+1) := by
  obtain ⟨ξ,M,_,_,hi,ho,_,_,hc,_⟩ := h.data
  have hh := WordJet.test_positive h.lower h.upper k (p w)
  have he := hh.trans (mul_le_mul_of_nonneg_left (ho w hw) h.lower)
  rw [← mul_assoc] at he
  have hn := pow_nonneg (zero_le_one.trans h.size) (w.card+1)
  have ha := he.trans (mul_le_of_le_one_left hn hc)
  have ht := map_add_le_add (testNorm k r) (p w-C (coeff 0 (p w))) (C (coeff 0 (p w)))
  rw [sub_add_cancel] at ht
  have hu : testNorm k r (C (coeff 0 (p w))) ≤ K^(w.card+1) := by
    simpa only [testNorm,radius_C,realNorm_eq] using hi.source w hw
  rw [mul_pow]
  exact ht.trans ((add_le_add ha hu).trans ((two_mul _).ge.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)) hn)))

end Small

namespace Small
variable (h : Small b t L j k H r K ε δ V p)
include h

theorem inverse (hn : n < (Contact.form t).2.2 i+1) (v w : κ) :
    let z := Contact.fill b t p (.inr (i,n,v,w))
    testNorm k r z ≤ 5 ∧ testNorm k r (z - C (V.gate (i,n,v,w))) ≤ δ := by
  intro z
  obtain ⟨ξ,M,hξ,hM,hi,ho,hs,hd,_,hm⟩ := h.data
  have hc := h.space.checks h.bounded hn
  obtain ⟨ht,he⟩ := hi.stable h.bounded h.size hξ hs hn hc
  have hf : testNorm k 1 z ≤ (M*Cut.Wall.feeAt κ L H K)^k*8 :=
    ht.bound (k := k) (h.bounded _ _ hn) h.size hM (fun i j x => ho _ (hc i j x)) v w
  have hu := (WordJet.test_positive h.lower h.upper k z).trans
    ((mul_le_mul_of_nonneg_left hf h.lower).trans hm)
  have hz : |coeff 0 z - V.gate (i,n,v,w)| ≤ δ/2 := by
    have hv := (he v w).trans hd
    rw [realNorm_eq] at hv
    exact hv
  constructor
  · have h₁ : |coeff 0 z| ≤ 4 := ht.2.2 v w
    have h₂ := (map_add_le_add (testNorm k r) (z-C (coeff 0 z)) (C (coeff 0 z))).trans
      (add_le_add hu (show testNorm k r (C (coeff 0 z)) ≤ 4 by simpa [testNorm] using h₁))
    rw [sub_add_cancel] at h₂
    exact h₂.trans (by linarith only [h.tolerance])
  rw [← sub_add_sub_cancel _ (C (coeff 0 z))]
  refine (map_add_le_add _ _ _).trans ((add_le_add hu ?_).trans_eq (add_halves δ))
  rw [← map_sub,testNorm,radius_C,realNorm_eq]
  exact hz

end Small

namespace Small
variable (h : Small b t L j k H r K ε δ V p)
include h

theorem closure (hm : 2*K ≤ M) (hv : 5 ≤ M) (he : 0 ≤ η)
    (hw : ∀ w, Ready ε t j w →
      testNorm k r (p w - Q.law ((w.map f).prod)) ≤ η*M^(w.card+1)) :
    Closure Q k r M η ε j t f (Contact.fill b t p) :=
  ⟨by linarith only [hv],he,
    fun w h₀ => (h.ordinary w h₀).trans
      (pow_le_pow_left₀ (mul_nonneg zero_le_two (zero_le_one.trans h.size)) hm _),
    fun _ _ hn v w => (h.inverse hn v w).1.trans hv,hw⟩

end Small

theorem radius_small (k : ℕ) (ha : 0 < α) (hδ : 0 < δ) (hA : 1 ≤ A) (hM : 1 ≤ M) :
    ∀ᶠ j : ℕ in atTop,
      let L := M * exp (Contact.fraction k (α/2) * j)
      1 ≤ L ∧ Arm.test α k j * L ≤ 1 ∧ Arm.test α k j * ((L*A)^k*8) ≤ δ/2 := by
  let V := M + (M*A)^k * 8
  have hh := Contact.close_room (div_pos (half_pos ha) (by positivity : (0:ℝ) < k+1))
    (V / min 1 (δ/2))
  filter_upwards [hh] with j hj
  obtain ⟨h₁,h₂,h₃⟩ := Contact.absorbed hA hM (half_pos ha).le k j
  have ht : Arm.test α k j * (V*Cut.Program.gain k j (α/2)) ≤ min 1 (δ/2) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hj
    rw [Arm.test,Cut.Program.gain,mul_left_comm,← exp_add,mul_comm V]
    exact le_trans (le_of_eq (by congr 2; ring)) hj
  exact ⟨h₁,(mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans
    (ht.trans (min_le_left ..)),(mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans
    (ht.trans (min_le_right ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
