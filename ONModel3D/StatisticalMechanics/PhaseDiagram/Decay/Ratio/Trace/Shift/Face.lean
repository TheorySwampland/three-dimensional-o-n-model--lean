module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Cone
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Input

/-! The six oriented coordinate normals. The observables of one side of a coordinate plane lie
above it for one of the two orientations, and the cone of ward/flux/cone.md (1) holds in
each of these frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState IsLocalL2)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n m : Normal} {u : Site}
  {k i : Fin 3} {up : Bool}

theorem opposite_mirror (n : Normal) (k : ℤ) (x : Site) :
    x + (k - (-n.ht) x) • (-n.v) = n.mirror (-k) x := by
  rw [Normal.mirror, AddMonoidHom.neg_apply]
  module

/-- The normal with the opposite orientation. -/
def opposite (n : Normal) : Normal where
  v := -n.v
  ht := -n.ht
  ht_v := by rw [AddMonoidHom.neg_apply, map_neg, neg_neg, n.ht_v]
  isom := by simpa using n.isom
  unit := by simpa using n.unit
  bound x := by simpa using n.bound x
  symm h := by simpa using n.symm h
  rp {S} _ μ h k := by
    intro A hA hs F hF
    simp only [opposite_mirror]
    have ht := n.mirror_preserving h (-k)
    have h1 := n.rp h (-k) (n.mirror (-k) '' A) (hA.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      have h2 : k ≤ (-n.ht) x := hs hx
      rw [AddMonoidHom.neg_apply] at h2
      change -k ≤ n.ht (n.mirror (-k) x)
      rw [n.ht_mirror]
      omega) _ (hF.pullback ht)
    refine h1.trans_eq (integral_congr_ae (.of_forall fun ω => ?_))
    have h3 : (ω ∘ n.mirror (-k)) ∘ n.mirror (-k) = ω :=
      funext fun x => congrArg ω (n.mirror_involutive (-k) x)
    change F (ω ∘ n.mirror (-k)) * F ((ω ∘ n.mirror (-k)) ∘ n.mirror (-k)) = _
    rw [h3, mul_comm]

/-- The normal of a coordinate plane that points to the side of the origin. -/
def face (k : Fin 3) (up : Bool) : Normal := if up then .axis k else opposite (.axis k)

theorem face_mirror (k : Fin 3) (up : Bool) (m : ℤ) :
    (face k up).mirror (-m) = (Normal.axis k).mirror (height up m) := by
  cases up
  · funext x
    have h := opposite_mirror (.axis k) (-m) x
    rw [neg_neg] at h
    exact h
  · rfl

theorem face_ht (k : Fin 3) (up : Bool) (x : Site) :
    (face k up).ht x = if up then 2 * x k else -(2 * x k) := by
  cases up <;> rfl

theorem face_v (k : Fin 3) (up : Bool) :
    (face k up).v = if up then Pi.single k 1 else -Pi.single k 1 := by
  cases up <;> rfl

theorem Oblique.opposite (h : Oblique n m u) : Oblique (opposite n) (opposite m) (-u) where
  flat := by
    change (-n.ht) (-u) = 0
    rw [AddMonoidHom.neg_apply, map_neg, h.flat, neg_neg]
  sum := by
    change -m.v = -n.v + -u
    rw [h.sum, neg_add]
  lift := by
    change (-m.ht) (-n.v) = 1
    rw [AddMonoidHom.neg_apply, map_neg, h.lift, neg_neg]

theorem oblique_axis (h : k ≠ i) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Oblique (.axis k) (.diag k i h s hs) (Pi.single i s) where
  flat := by simp [h]
  sum := by rw [Normal.diag_v, Normal.axis_v]
  lift := by simp [Ne.symm h]

/-- The cone for the four transverse unit vectors of a coordinate plane. -/
theorem face_cone (hr : IsReflectionPositiveState ν.toMeasure) (h : k ≠ i) (up : Bool) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (l : ℕ) :
    IsBound ν (face k up) ((tau (Pi.single i s) - 1) * tau (face k up).v ^ l) (144 / (l + 1)) := by
  cases up
  · have h1 := (oblique_axis h (s := -s) (by omega)).opposite
    rw [Pi.single_neg, neg_neg] at h1
    exact (h1.cone hr l).1
  · exact ((oblique_axis h hs).cone hr l).1

/-- One lattice step in any of the three directions. -/
theorem face_step (hr : IsReflectionPositiveState ν.toMeasure) (k i : Fin 3) (up : Bool) (l : ℕ) :
    IsBound ν (face k up) ((tau (Pi.single i 1) - 1) * tau (face k up).v ^ (l + 1))
      (144 / (l + 1)) := by
  have hl : (0:ℝ) < l + 1 := by positivity
  by_cases h : k = i
  · subst h
    have hb (a : ℕ) (ha : l ≤ a) : (1:ℝ) / (2 * a + 1) ≤ 144 / (l + 1) := by
      have : (l:ℝ) ≤ a := by exact_mod_cast ha
      rw [div_le_div_iff₀ (by positivity) hl]
      linarith
    cases up
    · have h1 := (step hr (face k false) l).smul hr (-1)
      rw [abs_neg, abs_one, one_mul] at h1
      have e : (-1:ℝ) • ((tau (face k false).v - 1) * tau (face k false).v ^ l) =
          (tau (Pi.single k 1) - 1) * tau (face k false).v ^ (l + 1) := by
        have h2 : tau (Pi.single k 1) * tau (face k false).v = 1 := by
          rw [← tau_add, face_v]
          simp [tau_zero]
        calc _ = -((tau (face k false).v - 1) * tau (face k false).v ^ l) := by rw [neg_one_smul]
          _ = (1 - tau (face k false).v) * tau (face k false).v ^ l := by ring
          _ = tau (Pi.single k 1) * tau (face k false).v * tau (face k false).v ^ l -
              tau (face k false).v * tau (face k false).v ^ l := by rw [h2]; ring
          _ = _ := by ring
      rw [e] at h1
      exact h1.mono (hb l le_rfl)
    · exact (step hr (face k true) (l + 1)).mono (hb (l + 1) (Nat.le_succ l))
  · refine (face_cone hr h up (.inl rfl) (l + 1)).mono ?_
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) hl (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
