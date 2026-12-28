module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Step

/-! # Diagonal pinches as products of equally spaced lattice spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {ν : Grid.Law} {t : Fin 3}

namespace HalfWord

theorem read_prod (w : HalfWord t) (σ : SpinConfiguration 2) :
    w.read σ = ∏ i : Fin w.letters.length, (σ (w.letters.get i).2).val (w.letters.get i).1 := by
  rw [← Fin.prod_ofFn]
  have he := List.ofFn_getElem_eq_map w.letters (fun a => (σ a.2).val a.1)
  exact congrArg List.prod he.symm

def forward (w : HalfWord t) (s : ℕ) : HalfWord t :=
  w.shift (along t s) (by simp)

def clamp (i : Fin 2) (s : ℕ) (w : HalfWord t) : HalfWord t :=
  ((w.forward s).insert i).forward s

def position (t : Fin 3) (s m : ℕ) : Site :=
  along t (((2 * m + 1) * s : ℕ) : ℤ)

def distance (t : Fin 3) (s m : ℕ) : Site :=
  along t (((2 * m) * s : ℕ) : ℤ)

theorem read_clamp (w : HalfWord t) (i : Fin 2) (s : ℕ) (σ : SpinConfiguration 2) :
    (clamp i s w).read σ =
      (σ (position t s 0)).val i * w.read (moveSpin (distance t s 1) σ) := by
  rw [clamp, forward, read_shift, read_insert, forward, read_shift]
  have he : moveSpin (along t s) (moveSpin (along t s) σ) =
      moveSpin (distance t s 1) σ := by
    funext x
    simp only [moveSpin, ← add_assoc, ← along_add, distance]
    congr 3
    push_cast
    ring
  rw [he]
  simp [position, moveSpin]

theorem advance (t : Fin 3) (s m : ℕ) :
    distance t s 1 + position t s m = position t s (m+1) := by
  rw [position, position, distance, ← along_add]
  congr 1
  push_cast
  ring

theorem advance_distance (t : Fin 3) (s m : ℕ) :
    distance t s 1 + distance t s m = distance t s (m+1) := by
  rw [distance, distance, distance, ← along_add]
  congr 1
  push_cast
  ring

theorem read_power (w : HalfWord t) (i : Fin 2) (s n : ℕ) (σ : SpinConfiguration 2) :
    ((clamp i s)^[n] w).read σ =
      (∏ j : Fin n, (σ (position t s j.val)).val i) *
        w.read (moveSpin (distance t s n) σ) := by
  induction n generalizing σ with
  | zero =>
    have hz : distance t s 0 = 0 := by simp [distance, along]
    have he : moveSpin 0 σ = σ := by funext v; simp [moveSpin]
    simp [hz, he]
  | succ n ih =>
    have he : moveSpin (distance t s n) (moveSpin (distance t s 1) σ) =
        moveSpin (distance t s (n+1)) σ := by
      funext x
      simp only [moveSpin, ← add_assoc, advance_distance]
    rw [Function.iterate_succ_apply', read_clamp, ih, he, Fin.prod_univ_succ, mul_assoc]
    simp only [moveSpin, advance, Fin.val_zero, Fin.val_succ]

end HalfWord

namespace Layer

open HalfWord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (L : Layer ν t H)

theorem clamp_pow (i : Fin 2) (s n : ℕ) (w : HalfWord t) :
    ((L.T^s * L.M i * L.T^s)^n) (L.V w) = L.V ((clamp i s)^[n] w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, mul_apply_eq_comp, L.T_shift,
      L.insert, L.T_shift, Function.iterate_succ_apply']
    rfl

theorem realizes (i : Fin 2) :
    Cone.Pinch.Realizes ν t L.V (fun s => L.T^s * L.M i * L.T^s) := by
  intro w
  refine ⟨w.letters.length + w.letters.length, fun s k _ => ?_⟩
  let l : Fin w.letters.length → Fin 2 := fun j => (w.letters.get j).1
  let x : Fin w.letters.length → Site := fun j => (w.letters.get j).2
  let y : Fin (2*k) → Site := fun j => HalfWord.position t s j.val
  let b := Fin.append (axisReflection t 0 ∘ x)
    (fun j => HalfWord.distance t s (2*k) + x j)
  refine ⟨Fin.append (fun _ : Fin (2*k) => i) (Fin.append l l), Fin.append y b, ?_, ?_⟩
  · intro u v huv
    simp only [Fin.append_left, y, HalfWord.position, along_time]
    rw [Nat.cast_sub (Fin.le_def.mp huv.le)]
    push_cast
    have h := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr (Fin.le_def.mp huv.le)))
      (Int.natCast_nonneg s)
    linarith only [h]
  · rw [L.clamp_pow, L.pair, kernel]
    unfold spinMoment
    apply congrArg Complex.ofReal
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    simp only [read_power]
    simp only [read_prod, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      Function.comp_apply, b, l, x, y, moveSpin]
    ring!

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
