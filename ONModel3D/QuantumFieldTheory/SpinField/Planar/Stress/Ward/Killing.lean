module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Generator

/-!
# Generating all smooth conformal Killing fields in dimension three
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing

open QFTInfra.Foundation QFTInfra.CFT
open scoped ContDiff


variable {V : Point 2 → Point 2}

/-- Testing translations, dilations, coordinate-plane rotations and
the three special conformal fields suffices for an additive,
real-homogeneous assertion about smooth conformal Killing fields. -/
theorem induction (hk : Killing V) (hV : ContDiff ℝ ∞ V)
    (P : (Point 2 → Point 2) → Prop) (hadd : ∀ U V, P U → P V → P (U + V))
    (hsmul : ∀ (r : ℝ) U, P U → P (r • U)) (hc : ∀ c, P (fun _ => c))
    (hi : P id) (hr : ∀ a b, P (rotateField a b))
    (hs : ∀ j, P (fun x => specialField x j)) : P V := by
  let w : Point 2 := fun a => along a (rate V) 0
  have h₀ := Realizes.translation (V 0) (hc _)
  have h₁ := Realizes.add hadd (Realizes.scale hsmul (rate V 0) (Realizes.dilation hi))
    (skew_realized V hadd hsmul hr)
  have h₂ := special_realized w hadd hsmul hs
  have hh : Realizes P (V 0) (rate V 0 • (1 : Matrix3) + skew V) w := by
    simpa only [smul_zero,zero_add,add_zero] using
      Realizes.add hadd (Realizes.add hadd h₀ h₁) h₂
  obtain ⟨U,hp,hl,hU,hz,hj,hg⟩ := hh
  have he : V = U := unique hk hV hl hU hz.symm
    (fun a b => (jac_origin hk a b).symm.trans (hj a b).symm) (fun a => (hg a).symm)
  exact he.symm ▸ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing
end
