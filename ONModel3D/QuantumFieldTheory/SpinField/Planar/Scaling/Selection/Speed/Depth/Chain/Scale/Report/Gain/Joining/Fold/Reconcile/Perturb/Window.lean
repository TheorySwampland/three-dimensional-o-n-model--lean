module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Price

/-! Use the fixed ordinary realization and its aperture for every altered reading. The error rate is uniform in the graph and in the chosen path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {s : ℕ} {x : X} {T : FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ} {D : ℝ} {R : ℕ → F.Tone → ℝ}

open Rebase (price probeAt)
open Contact (probe fraction)
open Meet.Weight (start)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6144 in
theorem window (h : Contact.Ordinary l F b P N p R ε D K c)
    (hp : ∀ s j w, Arm.Graded (p s j w))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hm : Margin ε b.inner b.outer)
    (k : ℕ) (hσ : 0 < σ) (hc : 4*σ ≤ c) :
    ∃ D' ≥ (1:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start D' (F.size t)) (N s), ∀ T : FormalMultilinearSeries ℝ X X,
      T 0 = 0 → price T k ≤ exp (allowance k σ*j) → ∀ x, ‖x‖ ≤ 1 → ∀ g : Words t → Direction,
      (∀ w, Ready ε t j w → testNorm k 1 (probeAt b p s j t T x w-g w) ≤ exp (-(4*σ)*j)) →
      |coeff k (Lag.replace T (Short.read b.unit b.base b.left b.right p s j t) x) -
       coeff k ((code b t).finish C (fill b t g))| ≤ exp (A*F.size t-σ*j) := by
  obtain ⟨L,H,hw⟩ := Cut.scheme_bound b.base b.inner b.outer
  obtain ⟨D₀,hD₀,hr⟩ := h.room hA hB hm L H
  obtain ⟨M,hM,hp'⟩ := h.price k _ (allowance_pos k hσ)
  have hk : 1 ≤ 2*K := one_le_mul_of_one_le_of_one_le one_le_two h.size
  let B := ceiling κ L H (2*K)
  have hb : 1 ≤ B := hk.trans (ceiling_le ..)
  have hf := Cut.Wall.fee_ge_one (κ := κ) L H hk
  have ht := (Contact.close_room (show 0 < 4*σ by positivity)
    (Cut.Wall.feeAt κ L H (2*K))).and (Contact.gain_room hf hM hσ k)
  obtain ⟨D',hD',hd⟩ := Contact.enlarge (F := F) ht hr.one
  obtain ⟨A,hA',ha⟩ := Contact.paid b.base b.inner b.outer
    (one_lt_two.trans_le hA) hB (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_mul_of_one_le_of_one_le one_le_two hb))
  refine ⟨D',hr.one.trans hD',A,hA',?_⟩
  filter_upwards [h.physical,hp'] with s hs hp₀ t hsize j hj T hT hprice x hx g hg
  have hd' := (Layer.later (F.size_nonneg t) hD').trans (mem_Icc.mp hj).1
  have he := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hD₀).trans hd',(mem_Icc.mp hj).2⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hd t j (mem_Icc.mp hj).1
  obtain ⟨r,_,hi⟩ := hs t hsize
  have hi' := transport (hi j he 0 (by simp)) h.size hc (Rebase.probe_zero hp b s j t T x)
  have hu := priced h.size hM (hp₀ t hsize j he) hprice hx
  rw [Rebase.short hT hp]
  exact step h.size hσ (hw _) (hr.valid t j hd') hi' hu hg h₀ h₁ h₂ h₃ (ha t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
