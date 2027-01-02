module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import Mathlib.Data.List.Forall2

/-! Compare the measured product with another indexing of the same marked legs. The common translation may depend on the word and on the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Network Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (marks Words)
open Survey (Index)
open Lag.Puncture (source)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {F : Flow.Frame κ} {b : Book κ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Exchange.Cost.Rate k}
    {l : Filter ℕ} {T : ℕ → ℕ} {α : ℝ}

def EstimateAt (l : Filter ℕ) (T : ℕ → ℕ) (U : ℤ → Expansion ℕ A X)
    (m : ℕ) (lab : Fin 2 → A → ℝ) (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (k P : ℕ) (r : ℕ → ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ D : ℕ, ∀ᶠ s in l, ∀ t : F.Tone,
  ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (T s), D ≤ j → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ u, Ready α t j u →
    let w := marks b t j u
    w.length ≤ P → ∀ (v : List Signal.Mark) (z : Site),
      List.Forall₂ (Close m) w (v.map (move z)) →
      (∀ i : Index v, ‖(v.get i).1‖ ≤ r j) →
      ∀ S V : Finset Site, ∀ h : ∀ i : Index w, (w.get i).1 ∈ S,
      ∀ h' : ∀ i : Index v, (v.get i).1 ∈ V,
        testNorm k 1 (Lag.read U s j x (source lab U s j x w h) -
          Lag.read U s j x (source lab U s j x v h')) ≤ exp (-σ*j)

abbrev Estimate (l : Filter ℕ) (T : ℕ → ℕ) (U : ℤ → Expansion ℕ A X)
    (m : ℕ) (lab : Fin 2 → A → ℝ) (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (k P : ℕ) :=
  EstimateAt l T U m lab F b α k P (fun j => 12*(width m:ℝ)^(j+1))

abbrev Large (l : Filter ℕ) (T : ℕ → ℕ) (U : ℤ → Expansion ℕ A X)
    (m : ℕ) (lab : Fin 2 → A → ℝ) (F : Flow.Frame κ) (b : Book κ) (α : ℝ) (k P : ℕ) :=
  EstimateAt l T U m lab F b α k P (fun j => (radius m j:ℝ))

theorem Large.short (h : Large l T U m lab F b α k P) :
    Estimate l T U m lab F b α k P := by
  obtain ⟨C,hC,σ,hσ,D,hD⟩ := h
  refine ⟨C,hC,σ,hσ,D,?_⟩
  filter_upwards [hD] with s hs t j hj hd x hx u hu w hw v z he hv
  refine hs t j hj hd x hx u hu hw v z he (fun i => (hv i).trans ?_)
  simp only [radius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (Nat.one_le_cast.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)) (by omega))
    (by norm_num)

theorem correspondence {u v : List Signal.Mark} {z : Site}
    (h : List.Forall₂ (Close m) u (v.map (move z))) :
    ∃ e : Index u ≃ Index v, ∀ i, Close m (u.get i) (move z (v.get (e i))) := by
  let e : Index u ≃ Index v := finCongr (h.length_eq.trans (List.length_map ..))
  refine ⟨e,fun i => ?_⟩
  have hi : i.val < (v.map (move z)).length := h.length_eq ▸ i.isLt
  have hh := h.get i.isLt hi
  simp only [List.get_eq_getElem,List.getElem_map] at hh
  exact hh

theorem reorder {u v : List Signal.Mark} (e : Index u ≃ Index v)
    {V : Finset Site} (hv : ∀ i : Index v, (v.get i).1 ∈ V) :
    raw lab U s j x (fun i => v.get (e i)) (fun i => hv (e i)) =
      Lag.read U s j x (source lab U s j x v hv) := by
  unfold raw
  refine congrArg _ (funext fun y => ?_)
  exact Fintype.prod_equiv e _ _ (fun i => rfl)

variable [Nonempty A] {hc : Meet.Mixing.Interior K} {hb : Baseline U s (-(j:ℤ))}

theorem Calibrated.estimate (h : Calibrated hc hb lab x p n₀ P (Relay.Positive.inner ρ))
    (hco : Consistent U s (-(j:ℤ))) (hm : Mobile U s j m x p P)
    {t : F.Tone} {u : Words t} (hu : Ready α t j u)
    (ha : Margin m j n₀ ρ (fun i : Index (marks b t j u) => (marks b t j u).get i))
    (hn : (marks b t j u).length ≤ P)
    {v : List Signal.Mark} {z : Site} (he : List.Forall₂ (Close m) (marks b t j u) (v.map (move z)))
    (hv : ∀ i : Index v, ‖(v.get i).1‖ ≤ (radius m j:ℝ))
    {S V : Finset Site}
    (h₀ : ∀ i : Index (marks b t j u), ((marks b t j u).get i).1 ∈ S)
    (h₁ : ∀ i : Index v, (v.get i).1 ∈ V) :
    testNorm k 1 (Lag.read U s j x (source lab U s j x (marks b t j u) h₀) -
      Lag.read U s j x (source lab U s j x v h₁)) ≤ exp (-(p.decay/4)*j) := by
  obtain ⟨e,hh⟩ := correspondence he
  have hlen : (marks b t j u).length ≤ j := by rw [Contact.marks_length]; exact hu.length
  rw [← reorder e h₁]
  exact h.aligned hco hm ((Fintype.card_fin _).trans_le hlen)
    ((Fintype.card_fin _).trans_le hn) ha z hh h₀ (fun i => h₁ (e i))
    (fun i => mem_box_norm.mpr (hv (e i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
