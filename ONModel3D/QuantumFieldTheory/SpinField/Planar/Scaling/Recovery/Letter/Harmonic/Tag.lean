module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Lipschitz

/-! The source coordinates and the calibration window can have
different sine frequencies. Their joint letter probabilities retain
bounded derivatives on the entire space of real inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open Layer.Match
open UniqueCFT.Report (Law)

variable {I A : Type} [Fintype I] [Fintype A] {w : I → ℝ}

theorem Through.stable {T : (I → ℝ) → Law A} (h : Through w T)
    (hw : ∀ i, 0 < w i) (ha : ∀ a x, AnalyticAt ℝ (fun z => (T z).mass a) x) :
    ∃ K : ℝ, Draw.Stable T K := by
  obtain ⟨B,hB,hb⟩ := h.bounds hw ha 1
  refine ⟨Fintype.card A * B,by positivity,fun x y => ?_⟩
  have hh (a : A) : |(T x).mass a - (T y).mass a| ≤ B * ‖y-x‖ := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    have hd (z) : ‖fderiv ℝ (fun u => (T u).mass a) z‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_one] using hb a z
    exact (convex_univ (𝕜 := ℝ) (E := I → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (ha a z).differentiableAt) (fun z _ => hd z) (Set.mem_univ x) (Set.mem_univ y)
  exact (Finset.sum_le_card_nsmul _ _ (B * ‖y-x‖) (fun a _ => hh a)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul,mul_assoc])

variable [DecidableEq I] (R : Tag.Vector I → Law A) (n : ℕ) {s t : ℝ}

theorem stable (hs : 0 < s) : ∃ K : ℝ, Draw.Stable (rule R n s) K :=
  (through R n s).stable (fun _ => hs) (analytic R n s)

def frequency (s t : ℝ) (k : Option I × Fin 2) : ℝ :=
  match k.1 with
  | none => t
  | some _ => s

theorem tagged (e : Tag.Gain) (s t : ℝ) :
    Through (frequency s t) (Tag.channel e (rule R n s) t) := by
  intro x y h
  have hr : rule R n s (Tag.source x) = rule R n s (Tag.source y) :=
    through R n s _ _ (fun k => h (some k.1,k.2))
  have hm : e.law t (Tag.extra x) = e.law t (Tag.extra y) := by
    have hu (j : Fin 2) : Real.sin (t * Tag.extra x j) = Real.sin (t * Tag.extra y j) :=
      h (none,j)
    ext b
    simp only [Tag.Gain.law,Law.array,Tag.Gain.coin,hu]
  unfold Tag.channel Tag.Gain.response
  rw [hr,hm]

theorem tagged_bounds (e : Tag.Gain) (hs : 0 < s) (ht : 0 < t) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a x,
      ‖iteratedFDeriv ℝ k (fun z => (Tag.channel e (rule R n s) t z).mass a) x‖ ≤ B := by
  refine (tagged R n e s t).bounds ?_ (Tag.channel_analytic e _ _ (analytic R n s)) k
  rintro ⟨(_|i),j⟩
  · exact ht
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
end
