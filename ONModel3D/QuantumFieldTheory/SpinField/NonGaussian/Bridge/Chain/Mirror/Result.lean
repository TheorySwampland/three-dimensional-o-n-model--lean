module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Free

/-! Step three of the route, reflection positivity of a double mark. For symmetric real coefficients the bridges marked on both sides of a lattice mirror have a nonnegative total weight in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter Set StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean)
open Projection
open Probe (field)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ENNReal Topology
open Signed (Sequence ofBox)
variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] {ι : Type} {U : Ultrafilter ι}
  {B : ι → Panel.Trial J} {a b : J} {R : ℝ} {V X Y T : P → P → ℝ}

/-- One experiment in a free box with its windows given on lattice sites. The parts of the
magnetic window are permuted by the mirror, and the two double windows are exchanged. -/
structure Mirrored (B : Panel.Trial J) (s : Windows (ofBox B) P) (a b : J)
    (n : Normal) (k : ℤ) (D : Finset Site) (u : P → Site → ℝ) (W : Site → ℝ)
    (π : Equiv.Perm P) : Prop where
  inside : D ⊆ B.box
  stable : ∀ x ∈ D, n.mirror k x ∈ D
  support : ∀ p x, u p x ≠ 0 → x ∈ D
  above : ∀ x, W x ≠ 0 → x ∈ D ∧ k ≤ n.ht x
  parts : ∀ p (x : ↥B.box), s.u p x = u p x.val
  left : ∀ x : ↥B.box, B.W a x = W x.val
  right : ∀ x : ↥B.box, B.W b x = W (n.mirror k x.val)
  paired : ∀ p x, u (π p) x = u p (n.mirror k x)

omit [Fintype J] [DecidableEq J] in
theorem Mirrored.lower {B : Panel.Trial J} {s : Windows (ofBox B) P} {n : Normal} {k : ℤ}
    {D : Finset Site} {u : P → Site → ℝ} {W : Site → ℝ} {π : Equiv.Perm P}
    (h : Mirrored B s a b n k D u W π) {t : P → ℝ} (ht : ∀ p, t (π p) = t p) {δ : ℝ}
    (hn : Near D B.box δ) (τ c : ℝ) :
    -((1+size D u W+|c|)^2 * Real.exp (2 * |τ| * ((∑ p, |t p|) * size D u W)) * δ) ≤
      wave (ofBox B).graph (ofBox B).W a b (s.blend t) τ c := by
  let v (x : Site) := ∑ p, t p * u p x
  have hv (x) : v (n.mirror k x) = v x := by
    unfold v
    simp only [← h.paired]
    rw [← Equiv.sum_comp π (fun p => t p * u p x)]
    exact Finset.sum_congr rfl fun p _ => by rw [ht]
  have hvD (x) (hx : v x ≠ 0) : x ∈ D := by
    obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact h.support p x (right_ne_zero_of_mul hp)
  have hWD (x) (hx : (W ∘ n.mirror k) x ≠ 0) : x ∈ D := by
    have := h.stable _ (h.above _ hx).1
    rwa [n.mirror_involutive k x] at this
  have hz : 0 ≤ size D u W := Finset.sum_nonneg fun x _ => by positivity
  have hM : ∑ x ∈ D, |W x| ≤ 1 + size D u W := by
    refine (Finset.sum_le_sum fun x _ => ?_).trans (le_add_of_nonneg_left zero_le_one)
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun p _ => abs_nonneg _)
  have hm : ∑ x ∈ D, |v x| ≤ (∑ p, |t p|) * size D u W := by
    rw [size,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (W x)))
      (Finset.sum_nonneg fun p _ => abs_nonneg (t p)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun p => |t p|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ p)) (abs_nonneg _)
  have hb (r : ℝ) := box_lower hn h.stable (fun x hx => (h.above x hx).2) hv hM hm (by linarith only [hz])
    r c
  have he (r : ℝ) := box_mean (V := W) (V' := W ∘ n.mirror k) h.inside
    (fun x hx => (h.above x hx).1) hWD hvD r c
  have h₁ := hb τ
  have h₂ := hb (-τ)
  rw [abs_neg] at h₂
  rw [he] at h₁ h₂
  let G (r : ℝ) (η : ↥B.box → Spin 2) := (dial (fun x => W x.val) 1 η - c) *
    (dial (fun x => (W ∘ n.mirror k) x.val) 1 η - c) * Real.exp (r * field (fun x => v x.val) 1 η)
  have hu : s.blend t = fun x : ↥B.box => v x.val := funext fun x => by
    rw [Windows.blend_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (t p * ·) (h.parts p x)
  have hw : wave (ofBox B).graph (ofBox B).W a b (s.blend t) τ c =
      1/2 * (mean (LY.energy B.graph 1) (G τ) + mean (LY.energy B.graph 1) (G (-τ))) := by
    have h₀ := wave_exp B.graph B.W a b (fun x : ↥B.box => v x.val) τ c
    have hc (η : ↥B.box → Spin 2) : centre B.W a b c η =
        (dial (fun x => W x.val) 1 η - c) * (dial (fun x => (W ∘ n.mirror k) x.val) 1 η - c) := by
      rw [centre,show B.W a = fun x => W x.val from funext h.left,
        show B.W b = fun x => (W ∘ n.mirror k) x.val from funext h.right]
    simp only [hc] at h₀
    rw [hu]
    exact h₀
  rw [hw]
  linarith only [h₁,h₂]

/-- It is enough to choose the box of index i with a rate that tends to infinity. The lemma
near_eventually provides such a box once the windows are fixed. -/
theorem near_rates {D Λ : ι → Finset Site} {z K : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hK : Tendsto K U atTop) (h : ∀ᶠ i in U, Near (D i) (Λ i) (Real.exp (-(K i * (1 + z i)))))
    (L : ℝ) : ∀ᶠ i in U, Near (D i) (Λ i) (Real.exp (-(L * (1 + z i)))) := by
  filter_upwards [h,hK.eventually_ge_atTop L] with i hi hl F hF hb
  refine (hi F hF hb).trans_le (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact mul_le_mul_of_nonneg_right hl (by linarith only [hz i])

/-- Reflection positivity of the double mark. The forms are the limits of the bridge integrals
Windows.form {a,b} between the parts, with the product of the two marked times. -/
theorem free_positive {s : ∀ i, Windows (ofBox (B i)) P}
    (h : Sequence (fun i => ofBox (B i)) U) (hr : Reads U s a b R V X Y T) (hab : a ≠ b)
    {n : ι → Normal} {k : ι → ℤ} {D : ι → Finset Site} {u : ι → P → Site → ℝ} {W : ι → Site → ℝ}
    {π : Equiv.Perm P} (hm : ∀ i, Mirrored (B i) (s i) a b (n i) (k i) (D i) (u i) (W i) π)
    (hn : ∀ K : ℝ, ∀ᶠ i in U,
      Near (D i) (B i).box (Real.exp (-(K * (1 + size (D i) (u i) (W i))))))
    {t : P → ℝ} (ht : ∀ p, t (π p) = t p) : 0 ≤ ∑ p, ∑ q, t p * t q * T p q := by
  refine positive h hr hab t fun τ c ε he => ?_
  obtain ⟨K,hK⟩ := error_small τ c (∑ p, |t p|) (Finset.sum_nonneg fun _ _ => abs_nonneg _) he
  filter_upwards [hn K] with i hi
  have hz : 0 ≤ size (D i) (u i) (W i) := Finset.sum_nonneg fun x _ => by positivity
  exact (neg_le_neg (hK _ hz)).trans ((hm i).lower ht hi τ c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
