module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Table

/-! The contact limit is the entropy defect of the same two finite
arms. Thus a comparison with a pulse cut only has to be checked on
the limiting law once, independently of the realizing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Table

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {b v w h : ℝ} {t : ℕ → ℝ}
    {P : FieldLaw 2} {f : ℝ → FieldLaw 2 → ℝ}

def defect (f : ℝ → FieldLaw 2 → ℝ) (P : FieldLaw 2) (v w : ℝ) :=
  f v P + f w P - f (v+w) P

theorem contact_limit (hf : Table ν S p F f) (hs : StripEntropy F b)
    (ht : Tendsto t atTop atTop) (hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P))
    (hv : 0 < v) (hw : 0 < w) :
    Tendsto (joint F v w ∘ t) atTop (𝓝 (defect f P v w)) := by
  have hk : P ∈ clusterLaws ν S p :=
    ⟨Selection.Speed.spacing ∘ t,tendsto_exp_neg_atTop_nhds_zero.comp ht,hy⟩
  have ha := (hf v hv P hk t ht hy).add (hf w hw P hk t ht hy)
  exact (ha.sub (hf _ (add_pos hv hw) P hk t ht hy)).congr
    (fun i => (Tube.contact_eq hs hv.le hw.le (t i)).symm)

def Compare (f : ℝ → FieldLaw 2 → ℝ) (P : FieldLaw 2) (d : Path → Path → ℝ≥0∞)
    (h : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (d (flats m) (flats n)).toReal ≤ defect f P (4*h*m) (4*h*n)

private theorem le_iff {g : ℕ → ℝ} {x y : ℝ} (hg : Tendsto g atTop (𝓝 y)) :
    (x : EReal) ≤ liminf (fun j => (g j : EReal)) atTop ↔ x ≤ y := by
  rw [le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨z,hy,hx⟩ := exists_between hn
    obtain ⟨i,hi,hj⟩ := ((h z (EReal.coe_lt_coe_iff.mpr hx)).and
      (hg.eventually_lt_const hy)).exists
    exact hj.not_ge (EReal.coe_le_coe_iff.mp hi)
  intro h a ha
  obtain ⟨z,hz,hx⟩ := EReal.exists_between_coe_real ha
  filter_upwards [hg.eventually_const_lt ((EReal.coe_lt_coe_iff.mp hx).trans_le h)] with j hj
  exact hz.le.trans (EReal.coe_le_coe_iff.mpr hj.le)

theorem contact_iff (hf : Table ν S p F f) (hs : StripEntropy F b)
    (ht : Tendsto t atTop atTop) (hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P))
    (hh : 0 < h) (d : Path → Path → ℝ≥0∞) :
    Tube.Contact F t d h ↔ Compare f P d h := by
  unfold Tube.Contact Compare
  apply forall_congr' fun m => forall_congr' fun n => forall_congr' fun hm => forall_congr' fun hn => ?_
  exact le_iff (hf.contact_limit hs ht hy (show 0 < 4*h*m by positivity)
    (show 0 < 4*h*n by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Table
end
