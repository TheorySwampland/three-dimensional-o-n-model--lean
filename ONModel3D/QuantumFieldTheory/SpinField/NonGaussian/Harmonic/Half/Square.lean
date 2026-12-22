module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Observable

/-! Lift a finite family of point words to a common fine lattice. The whole matrix is read from one reflected square on a sufficiently large box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame}

def entry (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (w u : Side P) : ℂ :=
  Cartesian.limit ν f v (Fin.append w.label u.label) (Fin.append w.color u.color) (combine w u)

def atMesh (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (w u : Side P) : ℂ :=
  Cartesian.lattice ν (2^i) (Fin.append w.label u.label) (Fin.append w.color u.color) (join w u i)

theorem entry_limit (h : Limit.Joint ν η f v) (w u : Side P) :
    Tendsto (fun a => atMesh ν (v a) w u) f (𝓝 (entry ν f v w u)) :=
  (Complex.continuous_ofReal.tendsto _).comp
    (Cartesian.moving h (u := id) tendsto_id _ _ (distinct w u) (lifted h w u))

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (w : Side P) :=
  observable ν (2^i) w.label w.color (sites w i)

theorem continuous_read (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (w : Side P) :
    Continuous (read ν i w) := observable_cont ..

theorem reflect (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) (w u : Side P) :
    atMesh ν i w u =
      ∫ σ, (read ν i w (σ ∘ P.mirror.site) : ℂ) * read ν i u σ ∂ν.toMeasure := by
  have he (σ : SpinConfiguration 2) :
      observable ν (2^i) (Fin.append w.label u.label) (Fin.append w.color u.color)
        (join w u i) σ = read ν i w (σ ∘ P.mirror.site) * read ν i u σ := by
    rw [join,append,observable_map,read,read]
  rw [atMesh,Cartesian.lattice,← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (congrArg Complex.ofReal (he σ)).trans (Complex.ofReal_mul ..)

theorem sum_positive (hν : IsFreeBoundaryState betaChi ν)
    {I : Type} [Fintype I] (w : I → Side P) (c : I → ℂ) (i r : ℕ)
    (hl : ∀ a j, sites (w a) i j ∈ localSide P.mirror r) :
    let z := ∑ a, ∑ b, conj (c a) * c b * atMesh ν i (w a) (w b)
    z.im = 0 ∧ 0 ≤ z.re := by
  let H (σ : SpinConfiguration 2) := ∑ a, c a * (read ν i (w a) σ : ℂ)
  have hc : Continuous H := continuous_finsetSum _ fun a _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_read ..))
  have hd : DependsOn H (localSide P.mirror r) := fun _ _ he =>
    Finset.sum_congr rfl fun a _ => congrArg (fun z : ℝ => c a * (z : ℂ))
      (observable_local ν (2^i) (w a).label (w a).color _ (hl a) he)
  let T (σ : SpinConfiguration 2) := σ ∘ P.mirror.site
  have ht : Continuous T := continuous_pi fun x => continuous_apply _
  let B (a b : I) (σ : SpinConfiguration 2) := conj (c a) * c b *
    ((read ν i (w a) (T σ) : ℂ) * read ν i (w b) σ)
  have hi (a b : I) : Integrable (B a b) ν.toMeasure :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp ((continuous_read ν i (w a)).comp ht)).mul
      (Complex.continuous_ofReal.comp (continuous_read ν i (w b))))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he (σ) : conj (H (σ ∘ P.mirror.site)) * H σ = ∑ a, ∑ b, B a b σ := by
    simp only [H,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  have hh := (P.state hν).complex r H hc hd
  dsimp only at hh ⊢
  simp_rw [he] at hh
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)] at hh
  simp_rw [integral_finsetSum _ (fun b _ => hi _ b)] at hh
  simpa only [B,T,integral_const_mul,reflect] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
