module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

/-! Both marked tests use the same free bridge law and the same
flat contact sequence. First exclude late returns and then use
that estimate to discard short or concentrated arms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open NonGaussian
open IntegerCharge.Growth.History (State)

theorem markedTests {ν : State} (hν : IsFreeBoundaryState betaChi ν) : MarkedTests ν := by
  intro hr p A K M hp hA hg hK hh hM hw V hm u H hH hf hc
  have hB : 10 ≤ (11:ℕ) := by decide
  have hl := late hν hp hA hg hM hw hB hK hh hr V hm hH hf hc
  exact ⟨hl,saving hν hp hA hg hB hK hh ⟨M,hM,hw⟩ V hm u H hH hf hc hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
