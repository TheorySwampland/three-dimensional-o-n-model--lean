module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Height

/-! Read the wedge forms and every constant cut from the same
family of scalar boost coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x : E} {d : ℂ}
    {G : Ground E} {T e : ℝ}

theorem Expansion.read (h : Expansion Ω M x d) (hm : StandardAt M Ω) :
    FiniteForm (localSpace M Ω) x ∧ form (localSpace M Ω) x = d.im := by
  have hf := (finite_iff hm).mpr (h.bounded hm)
  have he : Endpoint (localSpace M Ω) x := ⟨standard_space hm, hf⟩
  have hd := he.derivative
  simp_rw [boosted hm] at hd
  have hi := congrArg Complex.im (hd.unique h.derivative)
  exact ⟨hf,by simpa only [Complex.I_mul_im, Complex.ofReal_re] using hi⟩

theorem supports (K : Kinematics G) (H : Shift G)
    (hT : 0 < T) (hx : x ∈ network G (cone (vertical T)))
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (h : ∀ t > (0:ℝ), ∃ b c : ℝ, ∀ θ, ∃ d : ℂ,
      Expansion G.vacuum (G.net.alg (wedge t 0 θ)) x d ∧
        d.im = t * e / 2 + b * Real.cos θ + c * Real.sin θ) :
    Constants (network G) x ∧ Supports (network G) x T e := by
  have hfin (t : ℝ) (ht : 0 < t) (θ : ℝ) : FiniteForm (network G (wedge t 0 θ)) x := by
    obtain ⟨_,_,hw⟩ := h t ht
    obtain ⟨_,hd,_⟩ := hw θ
    exact (hd.read (hs t ht θ)).1
  refine ⟨constants K H hT hx (fun s hs => hfin s hs 0),
    hT, hx, fun t ht => hfin t (hT.trans_le ht), ?_⟩
  intro t ht
  obtain ⟨b,c,hw⟩ := h t (hT.trans_le ht)
  refine ⟨b,c,fun θ => ?_⟩
  obtain ⟨_,hd,he⟩ := hw θ
  exact (hd.read (hs t (hT.trans_le ht) θ)).2.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
