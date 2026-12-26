module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Reduce
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Error

/-! Both sign patterns admit the same reduction. The discrepancy
is real-linear in each marked slot, and the error estimate is uniform
over the first slot after normalizing its mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Ball QFTInfra.Foundation

variable {μ : FieldLaw 2} {T : RealTest →ₗ[ℝ] RealTest} {h r Δ : ℝ}
    {P Q N R : List RealTest} {f g : RealTest} {D : Set (Point 2)}

theorem diff_perm (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (hp : P.Perm Q)
    (hn : N.Perm R) : diff μ T P N = diff μ T Q R := by
  rw [diff,diff,moment_perm_left μ hp,moment_perm_right μ hn,
    moment_perm_left μ (hp.map T),moment_perm_right μ (hn.map T)]

theorem diff_swap (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest) (P N : List RealTest) :
    diff μ T P N = starRingEnd ℂ (diff μ T N P) := by
  rw [diff,diff,moment_swap μ P N,moment_swap μ (P.map T) (N.map T),map_sub]

private theorem diff_add (hm : RegularLaw μ) (T : RealTest →ₗ[ℝ] RealTest)
    (a b : RealTest) (P N : List RealTest) :
    diff μ T ((a+b)::P) N = diff μ T (a::P) N + diff μ T (b::P) N := by
  simp only [diff,List.map_cons,map_add,moment_add_left hm.products]
  abel

private theorem diff_smul (μ : FieldLaw 2) (T : RealTest →ₗ[ℝ] RealTest)
    (t : ℝ) (a : RealTest) (P N : List RealTest) :
    diff μ T ((t • a)::P) N = (t : ℂ) * diff μ T (a::P) N := by
  simp only [diff,List.map_cons,map_smul,moment_smul_left,mul_sub]

private theorem Within.parts (hp : Within D (f::P)) : Local.Inside D f ∧ Within D P :=
  List.forall_mem_cons.mp hp

theorem same (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    (hp : Within (axialBall h r) (f::g::P)) (hn : Within (axialBall h r) N)
    (hfg : ¬ Apart f g)
    (ih : ∀ Q R, Within (axialBall h r) Q → Within (axialBall h r) R →
      bad (Q++R) < bad ((f::g::P)++N) → diff μ T Q R = 0) :
    diff μ T (f::g::P) N = 0 := by
  obtain ⟨hf,hp⟩ := hp.parts
  obtain ⟨hg,hp⟩ := hp.parts
  have ha (a b c : RealTest) :
      diff μ T (a::(b+c)::P) N = diff μ T (a::b::P) N + diff μ T (a::c::P) N := by
    rw [diff_perm μ T (List.Perm.swap _ _ _) (.refl _),diff_add hm,
      diff_perm μ T (List.Perm.swap _ _ _) (.refl _),
      diff_perm μ T (List.Perm.swap a c P) (.refl N)]
  refine Contact.reduce (L := fun p s => diff μ T (p::s::P) N) (fun a b c => diff_add hm T a b (c::P) N)
    (fun t a c => diff_smul μ T t a (c::P) N) ha (errors hm hs ht hu hd hd' hp hn).1
    hf hg ?_
  intro p q hw hv hs' ht' he
  exact ih _ _ ((hp.cons ⟨hv,ht'.trans hg.2⟩).cons ⟨hw,hs'.trans hf.2⟩) hn
    (bad_lt hfg hs' ht' he (P++N))

theorem opposite (hm : RegularLaw μ) (hs : Shape h r) (ht : Acts Δ T)
    (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    (hp : Within (axialBall h r) (f::P)) (hn : Within (axialBall h r) (g::N))
    (hfg : ¬ Apart f g)
    (ih : ∀ Q R, Within (axialBall h r) Q → Within (axialBall h r) R →
      bad (Q++R) < bad ((f::P)++(g::N)) → diff μ T Q R = 0) :
    diff μ T (f::P) (g::N) = 0 := by
  obtain ⟨hf,hp⟩ := hp.parts
  obtain ⟨hg,hn⟩ := hn.parts
  have ha (a b c : RealTest) :
      diff μ T (a::P) ((b+c)::N) = diff μ T (a::P) (b::N) + diff μ T (a::P) (c::N) := by
    simp only [diff,List.map_cons,map_add,moment_add_right hm.products]
    abel
  refine Contact.reduce (L := fun p s => diff μ T (p::P) (s::N)) (fun a b c => diff_add hm T a b P (c::N))
    (fun t a c => diff_smul μ T t a P (c::N)) ha (errors hm hs ht hu hd hd' hp hn).2
    hf hg ?_
  intro p q hw hv hs' ht' he
  refine ih _ _ (hp.cons ⟨hw,hs'.trans hf.2⟩) (hn.cons ⟨hv,ht'.trans hg.2⟩) ?_
  rw [bad_perm (cross p q P N), bad_perm (cross f g P N)]
  exact bad_lt hfg hs' ht' he _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
