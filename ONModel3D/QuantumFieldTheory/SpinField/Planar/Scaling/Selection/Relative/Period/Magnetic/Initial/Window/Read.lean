module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normalize

/-! Evaluate the compact detector on any plain local graph, including
a jointly placed family of uncompressed magnetic diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open Network Network.Flow MeasureTheory Critical Finset
open Slot (Mass Local point scale shrinkBy readAt Room)
open Mark (Book Space inside)
open Mobius.Table (monic)
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d γ : ℝ}
    {g : Layout F u q} {n : ℕ} {i : Fin 2} {ψ : RealTest}

def observer (i : Fin 2) (ψ : RealTest) : Block := ⟨1,fun _ => i,fun _ => ψ⟩

theorem observer_value (ω : Field 2) :
    (observer i ψ).value ω = ω (componentTest i ψ) := by
  change (∏ _ : Fin 1, ω (componentTest i ψ)) = _
  rw [Fin.prod_univ_one]

theorem observer_integral (H : Mobius.Table → ℝ) :
    integrate (observer i ψ) H = ∫ y : Point 2, ψ y * H (MvPolynomial.X (i,y)) := by
  refine Eq.trans ?_ ((volume_preserving_piUnique (fun _ : Fin 1 => Point 2)).integral_comp'
    (fun y => ψ y * H (MvPolynomial.X (i,y))))
  refine integral_congr_ae (.of_forall fun x => ?_)
  change H (∏ j : Fin 1, MvPolynomial.X (i,x j)) * (∏ j : Fin 1, ψ (x j)) = _
  rw [Fin.prod_univ_one,Fin.prod_univ_one,mul_comm]
  rfl

theorem encoded_leaf (d : ℝ) (i : Fin 2) (y : Point 2) :
    encoded d (single i y) = MvPolynomial.X (i,y) := by
  rw [encoded,Mark.encode_word]
  change (∏ _ : Fin 1, (1:ℝ)^d • (MvPolynomial.X (i,y) : Mobius.Table)) = _
  rw [Fin.prod_univ_one,Real.one_rpow,one_smul]

variable [Fintype κ] {η : Wide} {o : F.Tables} {J : Space ℝ →ₗ[ℝ] ℝ}
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}
    {K : Critical.Interaction.Kernel 2} {L : Table.Map (Local F u)}
    (h : Room F u η γ) (ha : Mark.Agrees J K d)
    (ht : b.Printed J D F (Network.Flow.value F.cost F.period_pos o η.width))
    (hr : ∀ y ∈ tsupport ⇑ψ, 1 + F.protect < ‖y‖)
    (hl : Probe h.fit.one h.upper η i o (F.slice o η.width) ψ L)

include ha ht hr hl

theorem read (w : Local F u) (hp : Plain w.val) :
    N.eval _ (point η w) L = integrate (observer i ψ)
      (fun t => Mobius.Table.value K (encoded d w.val * t)) := by
  rw [hl,observer_integral]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport ⇑ψ
  · have hO := single_remote F i (hr y hy)
    have hw := hO.join h.fit h.upper w.property
    have hp' : Plain (join (single i y) w.val) := Plain.join (fun _ => rfl) hp
    have hm : Mark.word ℝ (join (single i y) w.val) ∈ inside ℝ :=
      Submodule.subset_span ⟨_,Mark.plain_interior h.fit hw hp',rfl⟩
    change ψ y * Slot.pairing h.fit.one h.upper η (single i y) o (F.slice o η.width)
      (point η w) = _
    rw [Slot.pairing_point,F.put_slice,b.state_eq J D ht hw
      (Slot.tuned_join F hO.tuned w.property.2.1),b.plain J D h.fit hw hp',ha _ hm,
      Mark.word_join,map_mul]
    dsimp only
    rw [← encoded_leaf d i y,mul_comm (Mark.encode d _)]
    rfl
  simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]

theorem on_single (g : Layout F u q) (m : ℕ) :
    OnPoints g η d (fun _ : Fin 1 => scale F m) (fun _ => 0) (observer i ψ)
      (Mobius.Table.value K) (fun Y => N.eval _ (shrink h m (Y 0)) L) := by
  intro x hx
  dsimp only
  rw [shrink_point,read h ha ht hr hl _ (Mark.plain_scale _ (graph_plain g (hx 0))),
    Fin.prod_univ_one]
  exact congrArg (fun v => integrate (observer i ψ) (fun t => Mobius.Table.value K (v*t)))
    (encode_single g d (scale F m) (hx 0))

theorem on_layout (g : Layout F u q) (S : Placement.Layout F u u n) (m : ℕ) :
    OnPoints g η d (fun j => scale F m * S.scale j)
      (fun j => (scale F m).val • S.center j) (observer i ψ) (Mobius.Table.value K)
      (fun Y => N.eval _ (shrink h m (S.product η h.fit.one h.upper Y)) L) := by
  intro x hx
  dsimp only
  let w := fun j => g.graph (x j)
  have hp : Plain (S.assemble w).val :=
    stack_plain _ (fun j => placed_plain g (S.scale j) (S.center j) (hx j))
  rw [S.product_point,shrink_point,read h ha ht hr hl _ (Mark.plain_scale _ hp)]
  have he := encoded_stack d (scale F m) (S.families w)
  have hu : encoded d (reduced h m (S.assemble w)).val =
      ∏ j, emit g d (scale F m * S.scale j) ((scale F m).val • S.center j) (x j) :=
    he.trans (prod_congr rfl fun j _ => encode_place g d (scale F m) (S.scale j) (S.center j) (hx j))
  rw [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
