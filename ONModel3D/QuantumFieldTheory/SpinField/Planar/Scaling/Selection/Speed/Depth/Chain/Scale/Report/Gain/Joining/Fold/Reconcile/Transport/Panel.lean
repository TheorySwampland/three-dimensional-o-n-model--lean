module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Product

/-! The clipping and normalization constants depend on the test order and the score cap. They are uniform over the moved lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g j s k : ℕ} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {w : List Signal.Mark}
    {B H c δ α : ℝ}


variable (hf : Fees K g mark q U l N)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hB : 1 ≤ B) (hs : Scores K g mark q l N B)
include hf he hB hs

open TreeJet.Leaf (charge charge_pos limit directional normalizer_bound inverse_root rootRate_pos)
open Exchange.Cost (Rate)
open Wedge (tolerance tolerance_pos)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4600 in
theorem panel (hco : ∀ s n, Consistent U s n) (r : Rate k) :
    ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), ∀ w, Expense.Record K g j w → ∀ x : X, ‖x‖ ≤ 1 →
      Exchange.Window.Panel K g j mark w U s (-(j:ℤ)) x (q s (-(j:ℤ))) r B (charge 1) B := by
  obtain ⟨d₀,h₀⟩ := hs
  obtain ⟨a,_,hu⟩ := Leaf.limit (A := A) (X := X) k B one_pos hB r.low_pos (tolerance_pos k)
  obtain ⟨a',_,hv⟩ := Leaf.directional (A := A) (X := X) k B one_pos hB r.low_pos (tolerance_pos k)
  have hc := div_pos (charge_pos one_pos) (by norm_num : (0:ℝ) < 3)
  obtain ⟨M,hM,d₁,h₁⟩ := hf a (Profile.degree a*(4*a)) _ hc
  obtain ⟨M',hM',d₂,h₂⟩ := hf a' (Profile.degree a'*(4*a')) _ hc
  obtain ⟨L,hL,d₃,h₃⟩ := hf (k+1) 1 _ (rootRate_pos k r.positive)
  obtain ⟨d₄,h₄⟩ := eventually_atTop.mp ((hu M hM).and
    ((hv M' hM').and (inverse_root k r.positive hL)))
  refine ⟨max (max d₀ d₁) (max (max d₂ d₃) d₄),?_⟩
  filter_upwards [h₀,h₁,h₂,h₃] with s h₀' h₁' h₂' h₃' j hj w hw x hx
  obtain ⟨hd,hj'⟩ := mem_Icc.mp hj
  let Y := Entry.thin m g j
  let T := Survey.panel K Y mark w
  let p := mean (q s (-(j:ℤ))) (Survey.sites K Y w)
  have hq := h₀' j (mem_Icc.mpr ⟨by omega,hj'⟩) w hw
  have hu' := h₁' j (mem_Icc.mpr ⟨by omega,hj'⟩) w hw x hx
  have hv' := h₂' j (mem_Icc.mpr ⟨by omega,hj'⟩) w hw x hx
  have hl := h₃' j (mem_Icc.mpr ⟨by omega,hj'⟩) w hw x hx
  obtain ⟨hu₁,hv₁,hl₁⟩ := h₄ j (by omega)
  have hp : (T).Positive p := hq.1
  have hy : (T).Positive (Profile.base ∘ Profile.test U s (-(j:ℤ))) := by rw [he]; exact hp
  have hn : (T).legs.card ≤ j := (Survey.panel_card ..).trans_le hw.parcel.count
  exact ⟨hw,hco s _,he ..,
    hu₁ T _ x p (Profile.test_graded U s _) hy hp hn (he ..) hq.subword (hq.overflow 1)
      (Survey.paid K Y mark w U s _ _ _ x a _ hy hp (he ..) hu'),
    hv₁ T _ x p (Profile.test_graded U s _) hy hp hn (he ..) hq.subword (hq.overflow 1)
      (Survey.paid K Y mark w U s _ _ _ x a' _ hy hp (he ..) hv'),
    fun i => normalizer_bound (hco s _) (by decide : 1 ≠ (0:ℕ)) hl hl₁ i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
