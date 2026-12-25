module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Well

/-! Readings do not depend on the order of the pieces and are linear in a window, and a
window `well ε` may change its scale when no other piece is met, `Null`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian compact_laplacian)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (continuous_laplacian)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L L' : ℕ} {s : Bool} {f g : Space → ℝ} {V W : List Piece} {A : List Atom}

theorem continuous_signed (s : Bool) : Continuous (signed s) := by
  cases s
  · exact Complex.continuous_conj
  · exact continuous_id

theorem continuous_atom (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (a : Atom) : Continuous (a.value i j ν R) := by
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  cases a with
  | pole s x => exact ((continuous_signed s).comp ((hc x).pow 2)).div_const _
  | wave s w =>
    exact ((continuous_signed s).comp
      (continuous_finsetSum _ fun x _ => continuous_const.mul (hc x))).div_const _

theorem continuous_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (A : List Atom) : Continuous (value i j ν R A) := by
  induction A with
  | nil =>
    change Continuous fun _ : SpinConfiguration N => (1:ℂ)
    exact continuous_const
  | cons a A ih =>
    have h : value i j ν R (a :: A) = fun σ => a.value i j ν R σ * value i j ν R A σ := by
      funext σ
      simp [value]
    rw [h]
    exact (continuous_atom i j ν R a).mul ih

theorem integrable_value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (A : List Atom) : Integrable (value i j ν R A) ν.toMeasure :=
  (continuous_value i j ν R A).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem read_perm (h : V.Perm W) : read i j ν V R = read i j ν W R := by
  have h1 (σ : SpinConfiguration N) : value i j ν R (V.map (Piece.atom R)) σ =
      value i j ν R (W.map (Piece.atom R)) σ := ((h.map _).map _).prod_eq
  simp only [read,mean,h1]

/-- The value of a window is a sum over the box. -/
theorem wave_value (s : Bool) (L : ℕ) (f : Space → ℝ) (R : ℕ) (σ : SpinConfiguration N) :
    ((Piece.wave s L f).atom R).value i j ν R σ = ∑ x ∈ box (L * R),
      ((f (Tensor.point R x) / (R:ℝ)^3 : ℝ) : ℂ) *
        (signed s (coord i j (σ x)) / (Real.sqrt (axial i j ν R) : ℂ)) := by
  rw [Piece.atom,Atom.value,sample_sum _ fun x => by simp]
  cases s
  · simp only [signed,Bool.false_eq_true,ite_false,map_sum,map_mul,Complex.conj_ofReal,
      Finset.sum_div,mul_div_assoc]
  · simp only [signed,ite_true,Finset.sum_div,mul_div_assoc]

theorem read_wave_add (s : Bool) (L : ℕ) (f g : Space → ℝ) (W : List Piece) (R : ℕ) :
    read i j ν (.wave s L (fun x => f x + g x) :: W) R =
      read i j ν (.wave s L f :: W) R + read i j ν (.wave s L g :: W) R := by
  have h (σ : SpinConfiguration N) :
      value i j ν R ((Piece.wave s L (fun x => f x + g x) :: W).map (Piece.atom R)) σ =
        value i j ν R ((Piece.wave s L f :: W).map (Piece.atom R)) σ +
          value i j ν R ((Piece.wave s L g :: W).map (Piece.atom R)) σ := by
    simp only [value,List.map_cons,List.prod_cons,wave_value,← add_mul,
      ← Finset.sum_add_distrib,add_div,Complex.ofReal_add]
  simp only [read,mean,h]
  rw [integral_add (integrable_value _ _ _ _ _) (integrable_value _ _ _ _ _),Complex.add_re]

theorem read_wave_smul (s : Bool) (L : ℕ) (c : ℝ) (f : Space → ℝ) (W : List Piece) (R : ℕ) :
    read i j ν (.wave s L (fun x => c * f x) :: W) R = c * read i j ν (.wave s L f :: W) R := by
  have h (σ : SpinConfiguration N) :
      value i j ν R ((Piece.wave s L (fun x => c * f x) :: W).map (Piece.atom R)) σ =
        c * value i j ν R ((Piece.wave s L f :: W).map (Piece.atom R)) σ := by
    simp only [value,List.map_cons,List.prod_cons,wave_value,← mul_assoc,Finset.mul_sum,
      mul_div_assoc,Complex.ofReal_mul]
  simp only [read,mean,h]
  rw [integral_const_mul,Complex.re_ofReal_mul]

theorem read_wave_sub (s : Bool) (L : ℕ) (f g : Space → ℝ) (W : List Piece) (R : ℕ) :
    read i j ν (.wave s L (fun x => f x - g x) :: W) R =
      read i j ν (.wave s L f :: W) R - read i j ν (.wave s L g :: W) R := by
  have h := read_wave_add (i := i) (j := j) (ν := ν) s L f (fun x => -1 * g x) W R
  rw [read_wave_smul] at h
  simpa only [neg_one_mul,← sub_eq_add_neg] using h

/-- The box only has to contain the window. -/
theorem read_wave_box (hR : 1 ≤ R) (h : tsupport f ⊆ ball 0 L) (h' : tsupport f ⊆ ball 0 L')
    (s : Bool) (W : List Piece) :
    read i j ν (.wave s L f :: W) R = read i j ν (.wave s L' f :: W) R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h1 {M : ℕ} (hM : tsupport f ⊆ ball 0 M) (x : Site) (hx : x ∉ box (M * R)) :
      f (Tensor.point R x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hs => hx ?_
    rw [Pressure.box_mem_iff]
    intro l
    have h2 := (Tensor.abs_apply_le (Tensor.point R x) l).trans (mem_ball_zero_iff.mp (hM hs)).le
    rw [Tensor.point_apply,abs_div,Nat.abs_cast,div_le_iff₀ hR',abs_le] at h2
    exact ⟨by exact_mod_cast h2.1,by exact_mod_cast h2.2⟩
  have h2 : sample R L f = sample R L' f := by
    ext x
    rw [sample_apply,sample_apply]
    split_ifs with h3 h4 h4
    · rfl
    · rw [h1 h' x h4,zero_div]
    · rw [h1 h x h3,zero_div]
    · rfl
  simp only [read,List.map_cons,Piece.atom,h2]

/-- One ordinary label at a site. -/
def Atom.site (s : Bool) (x : Site) : Atom := .wave s (Finsupp.single x 1)

/-- A window is the sum of its sites. -/
theorem read_wave_sum (s : Bool) (L : ℕ) (f : Space → ℝ) (W : List Piece) (R : ℕ) :
    read i j ν (.wave s L f :: W) R = ∑ x ∈ box (L * R), f (Tensor.point R x) / (R:ℝ)^3 *
      mean i j ν R (.site s x :: W.map (Piece.atom R)) := by
  have h (σ : SpinConfiguration N) :
      value i j ν R ((Piece.wave s L f :: W).map (Piece.atom R)) σ = ∑ x ∈ box (L * R),
        ((f (Tensor.point R x) / (R:ℝ)^3 : ℝ) : ℂ) *
          value i j ν R (.site s x :: W.map (Piece.atom R)) σ := by
    simp only [value,List.map_cons,List.prod_cons,wave_value,Finset.sum_mul,mul_assoc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Atom.site,Atom.value,Finsupp.sum_single_index (by simp),Complex.ofReal_one,one_mul]
  simp only [read,mean,h]
  rw [integral_finsetSum _ fun x _ => (integrable_value _ _ _ _ _).const_mul _,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul,Complex.re_ofReal_mul]

theorem laplacian_translate (f : Space → ℝ) (p x : Space) :
    laplacian (fun y => f (y - p)) x = laplacian f (x - p) := by
  have h (g : Space → ℝ) (k : Fin 3) :
      QuantumFieldTheory.SpinField.OrderedPhase.Newton.slope (fun y => g (y - p)) k =
        fun y => QuantumFieldTheory.SpinField.OrderedPhase.Newton.slope g k (y - p) := by
    funext y
    simp only [QuantumFieldTheory.SpinField.OrderedPhase.Newton.slope]
    rw [fderiv_comp_sub]
  simp only [laplacian,QuantumFieldTheory.SpinField.OrderedPhase.Newton.divField,h]

/-- The scale of a window at `p` changes freely when the annulus between the two scales
does not meet the word. -/
theorem well_change (hn : Null i j ν) (hW : Clear W) {p : Space} {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ ε') (hL : ‖p‖ + 2 * ε' < L)
    (hd : ∀ a ∈ W, Disjoint {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε'} a.region) :
    Tendsto (fun R => read i j ν (.well s L ε p :: W) R - read i j ν (.well s L ε' p :: W) R)
      atTop (𝓝 0) := by
  have hε0 := hε.trans_le hε'
  let φ : Space → ℝ := fun y => cap ε y + (-1) * cap ε' y
  have hφ : ContDiff ℝ 2 φ := (contDiff_cap ε).add (contDiff_const.mul (contDiff_cap ε'))
  let ψ : Space → ℝ := fun y => φ (y - p)
  have hc : Continuous fun x : Space => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  have hs : tsupport ψ ⊆ {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε'} := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const hc).inter
      (isClosed_le hc continuous_const))
    by_contra h
    refine hx ?_
    simp only [ψ,φ]
    rcases lt_or_ge ‖x - p‖ ε with h1 | h1
    · rw [cap_one hε h1.le,cap_one hε0 (h1.le.trans hε')]
      ring
    · have h2 : 3 / 2 * ε' < ‖x - p‖ := not_le.mp fun h3 => h ⟨h1,h3⟩
      rw [cap_zero hε (by linarith),cap_zero hε0 h2.le]
      ring
  have hball : tsupport ψ ⊆ ball 0 L := fun x hx => by
    rw [mem_ball_zero_iff]
    have h1 := (hs hx).2
    have h2 := norm_le_norm_sub_add x p
    linarith
  have h1 := (hn W s L ψ hW (hφ.comp (contDiff_id.sub contDiff_const))
    (.of_support_subset_isCompact (isCompact_closedBall 0 L) fun x hx =>
      ball_subset_closedBall (hball (subset_closure hx))) hball
    fun a ha => (hd a ha).mono_left hs).const_mul (-(4 * Real.pi)⁻¹)
  rw [mul_zero] at h1
  refine h1.congr fun R => ?_
  rw [← read_wave_smul,Piece.well,Piece.well,← read_wave_sub]
  congr 4
  funext x
  rw [laplacian_translate,Tensor.laplacian_add_mul (contDiff_cap ε) (contDiff_cap ε')]
  simp only [well]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
