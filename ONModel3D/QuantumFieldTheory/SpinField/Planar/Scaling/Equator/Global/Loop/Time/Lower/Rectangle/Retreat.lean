module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Placement
public import UniqueCFT.Entropy.Pulse.Short.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single boosted exterior contains the retreated rail and every
earlier probe. Its bound is uniform in the length of the rail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse.Short (Boosts ExteriorBound)
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open Window.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {C L D K d : ℝ} {n i : ℕ} {x : ℕ → ℝ} {u : Rail.Pair L}

def earlierSupport (u : Rail.Pair L) (D W : ℝ) (x : ℕ → ℝ) (i : ℕ) : Set Point :=
  u.val.lower ∪ ⋃ j : ℕ, ⋃ _ : j < i, develop (lineBox (x j) (-D) W D)

theorem retreat_loss (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N)) (hb : Boosts Ω N)
    (hC : 0 ≤ C) (he : ExteriorBound Ω (planeNet N) C)
    (hD : 0 < D) (hK : 0 < K) (hd : 1 ≤ d) (hi : i < n)
    (hplace : Line.Placement u D (K*d) d n x)
    {F B : VonNeumannAlgebra H} (hf : Factor F)
    (hF : F ≤ N.alg (develop (lineBox (x i) (-D) (K*d) D)))
    (hB : B ≤ N.alg (earlierSupport u D (K*d) x i)) :
    mutualInfo Ω F B ≤ C*(1+K+6*D) := by
  let P := develop (lineBox (x i) (-D) (K*d) D)
  let Q := earlierSupport u D (K*d) x i
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hp : IsOpen P := isOpen_develop (isOpen_lineBox _ _ _ _)
  have hq : IsOpen Q :=
    u.val.open_lower.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_develop (isOpen_lineBox _ _ _ _))
  have hout : boost (Line.factor d) '' Q ⊆ develop (Line.outer D (K*d) d (x i)) := by
    rintro _ ⟨p,hp',rfl⟩
    rcases hp' with h | h
    · exact hplace.exterior i hi ⟨p,h,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨hji,hj'⟩ := mem_iUnion.mp hj
    exact hplace.previous i hi j hji ⟨p,hj',rfl⟩
  have htarget : boost (Line.factor d) '' P ⊆ develop (Line.target D (K*d) d (x i)) :=
    hplace.project i hi
  let a := Line.height D d
  have ha : 0 < a := Line.height_pos hD hd'
  have ha' : a ≤ 3*D*d := by
    have e : a = D*(1+2*d) := by
      rw [show a = Line.height D d from rfl, Line.height, Line.factor, div_div_eq_mul_div]
      ring
    linarith only [e,mul_le_mul_of_nonneg_left hd hD.le]
  have hlong : 0 < K*d+2*a := by positivity
  have hsize : max (K*d+2*a) a ≤ (K+6*D)*d := by
    apply max_le
    · linarith only [ha']
    · linarith only [ha',mul_pos hK hd',mul_pos hD hd']
  have hs := he.frame hΩ hm hb hC (Line.factor_pos hd') hd' hlong ha hsize hp hq htarget hout hf hF
  have haQ : Apart F (N.alg Q) := by
    obtain ⟨V,_,hV⟩ := hb (Line.factor d) (Line.factor_pos hd')
    have hVF : conjugate V F ≤ planeNet N (Line.target D (K*d) d (x i)) := by
      rw [Line.target,planeNet_open N (isOpen_lineBox _ _ _ _)]
      exact (conjugate_mono V hF).trans ((hV P hp).le.trans (N.mono htarget))
    have hVQ : conjugate V (N.alg Q) ≤ planeNet N (Line.outer D (K*d) d (x i)) := by
      rw [hV Q hq,Line.outer,planeNet_open N isClosed_closure.isOpen_compl]
      exact N.mono hout
    have hdQ : Disjoint (Line.target D (K*d) d (x i)) (Line.outer D (K*d) d (x i)) :=
      lineBox_disjoint (x i-a) (-a) (K*d+2*a) a hd'
    have h := ((hm.locality hdQ).mono hVF hVQ).conjugate V⁻¹
    simpa only [conjugate_inv] using h
  have hs' : C*(1+(K+6*D)*d/d) = C*(1+K+6*D) := by
    rw [mul_div_cancel_right₀ _ hd'.ne']
    ring
  exact (hf.mutual_mono hΩ hB haQ).trans (hs.trans_eq hs')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
