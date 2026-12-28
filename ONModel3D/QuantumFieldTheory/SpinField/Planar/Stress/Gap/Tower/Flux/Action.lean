module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Price

/-! # A flux in a separated word, with all other slots moving -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul shift_shift shift_zero)

def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Site) (X Y : Observable) : ℝ :=
  ∫ σ, shift z X σ * Y σ ∂ν.toMeasure

variable {X Y : Observable} {z : Site} {j : ℕ}

theorem pairing_sum {α : Type} (s : Finset α) {f : α → Observable}
    (hf : ∀ a, IsBoundedObservable (f a)) (hY : IsBoundedObservable Y) :
    pairing ν z (∑ a ∈ s, f a) Y = ∑ a ∈ s, pairing ν z (f a) Y := by
  simp only [pairing, shift_sum, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum s fun a _ => (((hf a).translate z).mul hY).integrable ν

theorem pairing_smul (c : ℝ) :
    pairing ν z (c • X) Y = c * pairing ν z X Y := by
  simp only [pairing, shift_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem bounded (V : ι → PointSource n) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (j : ℕ) :
    IsBoundedObservable (F V i τ A k t j) := by
  unfold F
  refine IsBoundedObservable.smul (IsBoundedObservable.finsetSum _ ?_ _) _
  intro a
  refine IsBoundedObservable.finsetSum _ ?_ _
  intro b
  exact IsBoundedObservable.finsetSum _ (fun x => (atom_bounded V i τ j a b x).smul _) _

theorem pairing_F (hY : IsBoundedObservable Y) :
    pairing ν z (F V i τ A k t j) Y =
      quadrature A k t (n j) (fun a b x => pairing ν z (atom V i τ j a b x) Y) := by
  let f (a b : Fin 3) (x : Site) : Observable :=
    weight A t (n j) a b x • atom V i τ j a b x
  let s := nodes t (n j)
  have h₀ (a b x) : IsBoundedObservable (f a b x) := (atom_bounded V i τ j a b x).smul _
  have h₁ (a b) : IsBoundedObservable (∑ x ∈ s, f a b x) := .finsetSum _ (h₀ a b) _
  have h₂ (a) : IsBoundedObservable (∑ b, ∑ x ∈ s, f a b x) := .finsetSum _ (h₁ a) _
  rw [F, quadrature, pairing_smul, pairing_sum _ h₂ hY]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [pairing_sum _ (h₁ a) hY]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairing_sum _ (h₀ a b) hY]
  exact Finset.sum_congr rfl fun _ _ => pairing_smul _

def spectators (V : ι → PointSource n) (l : Fin m → ι) (j : ℕ) (x : Fin m → Site) :
    Observable := boxWord x (fun a => (V (l a)).X j)

theorem spectators_bounded (V : ι → PointSource n) (l : Fin m → ι) (j : ℕ)
    (x : Fin m → Site) : IsBoundedObservable (spectators V l j x) :=
  Transfer.group_bounded (fun a => (V (l a)).bounded j) x Finset.univ

theorem shift_atom (a b : Fin 3) (x : Site) :
    shift z (atom V i τ j a b x) =
      shift z ((V i).X j) * shift (z + x) ((V (τ (a,b))).X j) := by
  rw [← shift_shift]
  rfl

theorem pairing_atom (a b : Fin 3) (w : Site) (l : Fin m → ι) (x : Fin m → Site) :
    pairing ν z (atom V i τ j a b w) (spectators V l j x) =
      PointSource.reading ν V (Fin.cons (τ (a,b)) (Fin.cons i l)) j
        (Fin.cons (z+w) (Fin.cons z x)) := by
  rw [pairing, shift_atom, PointSource.reading, Transfer.productWord]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Pi.mul_apply, Fin.cons_zero, Fin.cons_succ, spectators, boxWord,
    shift, Function.comp_apply]
  rw [mul_assoc]
  exact mul_left_comm _ _ _

theorem pairing_word (l : Fin m → ι) (x : Fin m → Site) :
    pairing ν z (F V i τ A k t j) (spectators V l j x) =
      quadrature A k t (n j) (fun a b w =>
        PointSource.reading ν V (Fin.cons (τ (a,b)) (Fin.cons i l)) j
          (Fin.cons (z+w) (Fin.cons z x))) := by
  rw [pairing_F (spectators_bounded ..)]
  simp_rw [pairing_atom]

theorem shifted_position (a : Spacing) (x y : Site) :
    position a (x + y) = position a x + position a y := by
  ext r
  simp [position, mul_add]

theorem tendsto_center {ε : ℕ → ℕ} (hn : Tendsto ε atTop atTop)
    {z : ℕ → Site} {q u : Point 2} {w : ℕ → Point 2}
    (hz : Tendsto (fun j => position (mesh (ε j)) (z j)) atTop (𝓝 q))
    (hw : Tendsto w atTop (𝓝 u)) (t : ℝ) :
    Tendsto (fun j => position (mesh (ε j)) (z j + location t (ε j) (w j)))
      atTop (𝓝 (q + t • u)) := by
  simp only [shifted_position]
  exact hz.add (Stencil.tendsto_site (a := mesh ∘ ε)
    (mesh_vanishing.comp hn) (tendsto_const_nhds.smul hw))

def atPoint (H : PointSource.Collection ι) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (q : Point 2) {m : ℕ}
    (l : Fin m → ι) (y : Config 2 m) : ℝ :=
  integrate A k t (fun a b u => H (m+2) (Fin.cons (τ (a,b)) (Fin.cons i l))
    (Fin.cons (q+t • u) (Fin.cons q y)))

theorem center_limit (hn : Tendsto n atTop atTop) (h : PointSource.Joint ν V H)
    (ht : 0 < t) (hA : ContinuousOn A unitShell) (k : ℕ)
    (i : ι) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → ι)
    {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop)
    {z : ℕ → Site} {x : ℕ → Fin m → Site} {q : Point 2} {y : Config 2 m}
    (hz : Tendsto (fun j => position (mesh (n (β j))) (z j)) atTop (𝓝 q))
    (hx : Tendsto (fun j => position (mesh (n (β j))) ∘ x j) atTop (𝓝 y))
    (hy : ∀ u ∈ unitShell, Function.Injective (Fin.cons (q+t • u) (Fin.cons q y))) :
    Tendsto (fun j => pairing ν (z j) (F V i τ A k t (β j)) (spectators V l (β j) (x j)))
      atTop (𝓝 (atPoint H i τ A k t q l y)) := by
  simp_rw [pairing_word]
  refine quadrature_limit (hn.comp hβ) ht hA k ?_
  intro γ hγ w u _ hu hw a b
  let φ := β ∘ γ
  have hφ : Tendsto φ atTop atTop := hβ.comp hγ
  let Z := fun j => z (γ j) + location t (n (φ j)) (w j)
  let X : ℕ → Fin (m+2) → Site := fun j => Fin.cons (Z j) (Fin.cons (z (γ j)) (x (γ j)))
  have he : Tendsto (fun j => position (mesh (n (φ j))) ∘ X j) atTop
      (𝓝 (Fin.cons (q+t • u) (Fin.cons q y))) := by
    simp only [X, Stencil.position_cons]
    exact Stencil.tendsto_cons (tendsto_center (hn.comp hφ) (hz.comp hγ) hw t)
      (Stencil.tendsto_cons (hz.comp hγ) (hx.comp hγ))
  have hh := h.converges hφ (Fin.cons (τ (a,b)) (Fin.cons i l)) [] X _ (hy u hu) he
  rw [one_mul] at hh
  exact hh

theorem shell_bounds {u : Point 2} (ht : 0 < t) (hu : u ∈ unitShell) :
    t / 2 ≤ ‖t • u‖ ∧ ‖t • u‖ ≤ 2 * t := by
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  constructor
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_iff_one_le_mul₀ (by norm_num : (0:ℝ) < 2)).mpr
        (by rw [mul_comm]; exact hu.1.trans (Scaling.Collision.Ring.radius_le_two_norm u))) ht.le
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((Scaling.Collision.norm_le_radius _).trans hu.2) ht.le

theorem clear_center {y : Config 2 m} (ht : 0 < t) (hy : Function.Injective y)
    (hs : ∀ a, 2*t < ‖y a‖) (u : Point 2) (hu : u ∈ unitShell) :
    Function.Injective (Fin.cons ((0 : Point 2)+t • u) (Fin.cons 0 y)) := by
  obtain ⟨hl, hh⟩ := shell_bounds ht hu
  rw [zero_add]
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_,hy⟩⟩
  · rintro ⟨a, ha⟩
    cases a using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at ha
      rw [← ha, norm_zero] at hl
      linarith
    | succ a =>
      rw [Fin.cons_succ] at ha
      rw [← ha] at hh
      linarith [hs a]
  · rintro ⟨a, ha⟩
    have he := hs a
    rw [ha, norm_zero] at he
    linarith

theorem single_limit (hn : Tendsto n atTop atTop) (h : PointSource.Joint ν V H)
    (ht : 0 < t) (hA : ContinuousOn A unitShell) (k : ℕ)
    (i : ι) (τ : Fin 3 × Fin 3 → ι) (l : Fin m → ι)
    {x : ℕ → Fin m → Site} {y : Config 2 m}
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y))
    (hy : Function.Injective y) (hs : ∀ a, 4*t < ‖y a‖) :
    Tendsto (fun j => Transfer.productWord ν
      (Fin.cons (F V i τ A k t j) (fun a => (V (l a)).X j)) (Fin.cons 0 (x j))) atTop
      (𝓝 (result H i τ A k t l y)) := by
  have hz : Tendsto (fun j => position (mesh (n j)) (0 : Site)) atTop (𝓝 0) := by
    have he (j) : position (mesh (n j)) 0 = 0 := by ext a; simp [position]
    simp only [he, tendsto_const_nhds]
  have he : atPoint H i τ A k t 0 l y = result H i τ A k t l y := by
    simp only [atPoint, integrate, density, zero_add, result]
  rw [← he]
  refine (center_limit hn h ht hA k i τ l (β := id) tendsto_id
    (z := fun _ => 0) hz hx (clear_center ht hy (fun a => by linarith [hs a]))).congr' (.of_forall fun j => ?_)
  dsimp only [id_eq]
  rw [pairing, Transfer.productWord]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, shift, Function.comp_apply, spectators, boxWord]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
