module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Load
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Point

/-! The limits of the sums over all paths. The crossed mark and the pair of arms at a point depend continuously on the point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ : Point 2 → ℝ} {b : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {Λ : ι → Finset Site} {x : Point 2}

theorem continuousAt_seq {Φ : Point 2 → ℝ} (h : ∀ X : ℕ → Point 2, Tendsto X atTop (𝓝 x) →
    Tendsto (fun k => Φ (X k)) atTop (𝓝 (Φ x))) : ContinuousAt Φ x :=
  tendsto_nhds_iff_seq_tendsto.mpr h

variable (W : World ν η U v)
include W

/-- The pair of two arms of one mark depends continuously on the site. -/
theorem both_continuous (hψ : Around r δ x φ) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t) :
    ContinuousAt (bothMass ν U v φ b) x := by
  have hO : IsOpen {Z : Unit → Point 2 | dist (Z ()) x < δ/2} := isOpen_lt (by fun_prop) continuous_const
  have h := moving_continuous (U := U) (v := v) (Φ := fun Z : Unit → Point 2 => bothMass ν U v φ b (Z ()))
    (s := fun i z => smear ν (v i) ![φ,φ,b,b] tripleLabel z -
      2*(smear ν (v i) (fun _ : Unit => φ) ringLabels z*smear ν (v i) ![φ,b,b] headLabels Empty.elim)) W.joint.grows hO
    fun Z hZ z hz => by
      have hZ' : dist (Z ()) x < δ/2 := hZ
      have ha : Around r (δ/2) (Z ()) φ := ⟨hψ.continuous,hψ.nonneg,hψ.inside,fun Y hY => by
        have h₁ := hψ.away Y hY
        have h₂ := dist_triangle Y (Z ()) x
        linarith only [h₁,h₂,hZ']⟩
      have e : z = fun i _ => z i () := rfl
      have h₁ := (full_triple W ha hb (half_pos hδ) hr (x := fun i => z i ()) (hz ())).1
      have h₂ := full_ring W ha (half_pos hδ) (x := fun i => z i ()) (hz ())
      exact h₁.sub ((h₂.mul (full_head W ha hb hr).1).const_mul 2)
  have h' := h.continuousAt (x := fun _ => x) (hO.mem_nhds (by
    change dist x x < δ/2
    rw [dist_self]; exact half_pos hδ))
  exact h'.comp (f := fun X (_ : Unit) => X) (continuous_pi fun _ => continuous_id).continuousAt

theorem Hall.plain (H : Hall ν U v r δ π a ψ Λ) (C : Cast t r δ π a ψ) (p : P) :
    Tendsto (fun i : H.S => plainSum (Λ i) ν (v i) π (a p) (a p)) H.g (𝓝 (∫ X, π X*(legsValue ν U v (a p) (a p) X/2))) := by
  have hX (X : Point 2) (h : X ∈ closure (Function.support π)) : ‖X‖ < t := (C.closed h).trans_lt C.near
  have ho : IsOpen {x : Point 2 | ‖x‖ < t} := isOpen_lt continuous_norm continuous_const
  refine (H.sweep C W.joint.grows (f := fun i x => (H.stage i).legLeg x ((H.stage i).leg p) ((H.stage i).leg p))
    (Φ := fun X => legsValue ν U v (a p) (a p) X/2) (fun X h =>
    ((continuous_legs W (C.leg p) (C.leg p)).continuousAt (ho.mem_nhds (hX X h))).div_const 2) (fun X h =>
      div_nonneg ((good_legs W (C.leg p) (C.leg p)).nonneg W.joint (fun k => by
        fin_cases k <;> exact (C.leg p).nonneg) (spots_one (hX X h))) zero_le_two) fun y X _ hs => H.pair y X hs p).congr fun i => ?_
  rw [plainSum,H.weigh_site]
  rfl

theorem Hall.crossed (H : Hall ν U v r δ π a ψ Λ) (C : Cast t r δ π a ψ) (p : P) (k : ℕ) (q : P) :
    Tendsto (fun i : H.S => crossSum (Λ i) ν (v i) π (a p) (ψ k) (a q)) H.g
      (𝓝 (∫ X, π X*((∫ y, ψ k y*crossValue ν U v (a p) (a q) X y)/4))) := by
  have hX (X : Point 2) (h : X ∈ closure (Function.support π)) : ‖X‖ ≤ r := C.closed h
  have ha (X : Point 2) (h : X ∈ closure (Function.support π)) : Around r δ X (ψ k) := C.mark_closed h k
  have h₁ := H.sweep C W.joint.grows (f := fun i x => (H.stage i).double x*((H.stage i).linked x
    ((H.stage i).leg p) ((H.stage i).mark k) ((H.stage i).leg q)/4)) (Φ := fun X => (∫ y, ψ k y*crossValue ν U v (a p) (a q) X y)/4) (fun X h =>
    (continuousAt_seq fun Y hY => (cross_mass W (C.leg p) (C.leg q) (ha X h) C.near C.gap ((hX X h).trans_lt C.near)).2 Y
      hY).div_const 4) (fun X h => div_nonneg (cross_mass_nonneg W (C.leg p) (C.leg q) (ha X h) C.near C.gap
        ((hX X h).trans_lt C.near)) (by norm_num)) fun y X h hs => by
      rw [← (crossMass_eq W (ha X h) (C.leg p) (C.leg q) C.gap C.near (hX X h)).2]
      exact H.cross y X hs p k q
  obtain ⟨n,c,hw⟩ := H.regular.within {p} {q} {k} (t := 1) (t' := 1) (s := 1) zero_le_one zero_le_one zero_le_one
  have hc {K I : Type} (a : K → I → ℝ) (j : K) : Site.comb {j} 1 a = a j := by simp [Site.comb]
  simp only [hc] at hw
  have h₂ := H.vanish (cross_average H.regular hw)
  have h₃ := h₂.add h₁
  rw [zero_add] at h₃
  refine h₃.congr fun i => ?_
  rw [crossSum,H.weigh_site,← add_div,← Finset.sum_add_distrib]
  refine congrArg (·/_) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_add]
  exact congrArg _ (sub_add_cancel _ _)

theorem Hall.arms (H : Hall ν U v r δ π a ψ Λ) (C : Cast t r δ π a ψ) (p : P) (k : ℕ) :
    Tendsto (fun i : H.S => armsSum (Λ i) ν (v i) π (a p) (ψ k) (ψ k) (a p)) H.g
      (𝓝 (∫ X, π X*(bothMass ν U v (ψ k) (a p) X/16))) := by
  have ha (X : Point 2) (h : X ∈ closure (Function.support π)) : Around r δ X (ψ k) := C.mark_closed h k
  have h₁ := H.sweep C W.joint.grows (f := fun i x => (H.stage i).double x*(linkedArms (H.stage i) x
    ((H.stage i).mark k) ((H.stage i).leg p)/16)) (Φ := fun X => bothMass ν U v (ψ k) (a p) X/16) (fun X h =>
    (both_continuous W (ha X h) (C.leg p) C.gap C.near).div_const 16) (fun X h => div_nonneg (both_mass_nonneg W (C.leg p) (ha X h) C.near
      C.gap ((C.closed h).trans_lt C.near)) (by norm_num)) fun y X h hs => H.both y X hs p k
  obtain ⟨n,c,hw⟩ := H.regular.within {p} {p} {k} (t := 1) (t' := 1) (s := 1) zero_le_one zero_le_one zero_le_one
  have hc {K I : Type} (a : K → I → ℝ) (j : K) : Site.comb {j} 1 a = a j := by simp [Site.comb]
  simp only [hc] at hw
  have hw' : Site.Within H.stage n c (fun _ => 0) (fun i => (H.stage i).mark k) fun i => (H.stage i).leg p :=
    ⟨hw.one,fun _ => le_rfl,hw.ψ_nonneg,hw.b_nonneg,
      fun i => smul_nonneg (zero_le_one.trans hw.one) (H.stage i).ordinary,hw.ψ_le,hw.b_le⟩
  have h₂ := H.vanish (arms_average H.regular hw')
  have h₃ := h₂.add h₁
  rw [zero_add] at h₃
  refine h₃.congr fun i => ?_
  rw [armsSum,H.weigh_site,← add_div,← Finset.sum_add_distrib]
  refine congrArg (·/_) (Finset.sum_congr rfl fun x _ => ?_)
  rw [← mul_add]
  exact congrArg _ (sub_add_cancel _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
