module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Extraction


/-! Keep either endpoint of a shell reading in a Banach space.
Testing it after coefficient extraction recovers every convergent
scalar observation at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


variable [DecidableEq ι] {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [CompleteSpace E]
    (β : X →L[ℝ] Z →L[ℝ] E) {x : ι → ℕ → X} {z : ι → ℕ → Z} {d : ℕ → E}

def numerator (A : ι → ι → ℕ → ℝ) (x : ι → ℕ → X) (z : ι → ℕ → Z)
    (d : ℕ → E) (t : ℝ) : E :=
  (pencil A t).det • series d t +
    t • ∑ i, ∑ j, (pencil A t).adjugate i j • β (series (x i) t) (series (z j) t)

theorem analytic_numerator (hA : ∀ i j, fast (A i j)) (hx : ∀ i, fast (x i))
    (hz : ∀ i, fast (z i)) (hd : fast d) :
    AnalyticOnNhd ℝ (numerator β A x z d) (Set.Icc 0 1) := by
  intro t ht
  refine ((analytic_det (pencil_entry hA) _ ht).smul (hd.analytic _ ht)).add
    (analyticAt_id.smul (Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j _ =>
        (analytic_adjugate hA i j t ht).smul ?_))
  exact (β.analyticAt_bilinear _).comp (((hx i).analytic _ ht).prod ((hz j).analytic _ ht))

theorem test_numerator (hA : ∀ i j, fast (A i j)) (hx : ∀ i, fast (x i))
    (hz : ∀ i, fast (z i)) (hd : fast d)
    (L : E →L[ℝ] ℝ) (P : X →L[ℝ] ℝ) (Q : Z →L[ℝ] ℝ)
    (hb : ∀ a b, L (β a b) = P a * Q b)
    (hf : solves A (fun j n => Q (z j n)) (fun i n => P (x i n)) (fun n => L (d n)) f) :
    ∀ᶠ t in 𝓝 (0:ℝ), L (numerator β A x z d t) = (pencil A t).det * series f t := by
  have hh := identity hA (fun j => (hz j).map Q) (fun i => (hx i).map P) (hd.map L) hf
  filter_upwards [hh,Metric.ball_mem_nhds (0:ℝ) one_pos] with t he ht
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  simp only [he,numerator,map_sum,map_add,map_smul,smul_eq_mul,hb,
    hd.test L ht.le,fun i => (hx i).test P ht.le,fun j => (hz j).test Q ht.le]

theorem represent (hA : ∀ i j, fast (A i j)) (hx : ∀ i, fast (x i))
    (hz : ∀ i, fast (z i)) (hd : fast d) :
    ∃ v : E, ∀ (L : E →L[ℝ] ℝ) (P : X →L[ℝ] ℝ) (Q : Z →L[ℝ] ℝ),
      (∀ a b, L (β a b) = P a * Q b) →
      ∀ (f : ℕ → ℝ) (s : ℝ), ordinary f s →
        solves A (fun j n => Q (z j n)) (fun i n => P (x i n)) (fun n => L (d n)) f →
        L v = s := by
  obtain ⟨v,hv⟩ := extract (analytic_det (pencil_entry hA))
    (pencil_zero.trans_ne one_ne_zero) (analytic_numerator β hA hx hz hd)
  exact ⟨v,fun L P Q hb f s hs hf => hv L f s hs
    (test_numerator β hA hx hz hd L P Q hb hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
